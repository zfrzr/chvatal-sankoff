#!/usr/bin/env bash
set -euo pipefail
DIR="$(cd "$(dirname "$0")" && pwd)"
SOLVER="$DIR/../corner-mem/target/release/corner-mem"
if [[ ! -x "$SOLVER" ]]; then
    (cd "$DIR/../corner-mem" && cargo build --release)
fi
TMP="/tmp/corner_checker_test_$$"
mkdir -p "$TMP"
trap 'rm -rf "$TMP"' EXIT

CHECKER="$TMP/corner_checker"
g++ -O2 -fopenmp -fsanitize=undefined,address -std=c++17 -o "$CHECKER" "$DIR/corner_checker.cpp"

expect_fail() {
    local label="$1"
    local file="$2"
    echo "$label"
    if "$CHECKER" "$file" >/dev/null 2>&1; then
        echo "ERROR: checker accepted invalid certificate ($label)!" >&2
        exit 1
    else
        echo "  correctly rejected."
    fi
}

CERT="$TMP/w12.ecert"
CERT="$CERT" WORK_DIR="$TMP/bfs" "$SOLVER" 6 30 1e-8 >/dev/null 2>&1
echo "[1] Positive check (W=12, VBITS=24):"
"$CHECKER" "$CERT"

CERT32="$TMP/w6_v32.ecert"
VBITS=32 CERT="$CERT32" WORK_DIR="$TMP/bfs32" "$SOLVER" 3 30 1e-8 >/dev/null 2>&1
echo "[1b] Positive check (W=6, VBITS=32):"
"$CHECKER" "$CERT32"

# Corrupt R in header by +1 (offset 5*8 = 40 bytes): MUST FAIL!
cp "$CERT" "$TMP/bad_r.ecert"
python3 -c '
p = "'"$TMP/bad_r.ecert"'"
d = bytearray(open(p, "rb").read())
r = int.from_bytes(d[40:48], "little", signed=True)
d[40:48] = (r + 1).to_bytes(8, "little", signed=True)
open(p, "wb").write(d)
'
expect_fail "[2] Negative check (R+1 in header — must fail):" "$TMP/bad_r.ecert"

# Corrupt a potential byte near the end of the values payload: MUST FAIL!
cp "$CERT" "$TMP/bad_u.ecert"
python3 -c '
p = "'"$TMP/bad_u.ecert"'"
d = bytearray(open(p, "rb").read())
d[-18] ^= 0xFF
open(p, "wb").write(d)
'
expect_fail "[3] Negative check (corrupted potential — must fail):" "$TMP/bad_u.ecert"

# T0-1 PoC: forged n=0 / dense_off=[0,0] decoupling lookup() from main loop: MUST FAIL!
python3 -c '
import struct
p = "'"$TMP/forged_n0.ecert"'"
MAGIC = 0x434f524e43525431
w = 2
hdr = struct.pack("<15Q", MAGIC, w, 24, 30, 0, (1 << 62) - 1, 0, 1, 6, 1, 0, 1, 1, 1, 3)
pot_off = struct.pack("<3q", 0, 0, 0)
bk_map = struct.pack("<16I", *([0] * 16))
dense_bk = struct.pack("<1I", 0)
dense_off = struct.pack("<2Q", 0, 0)
hi_bits = struct.pack("<1Q", 1)
sel0 = struct.pack("<1Q", 1)
lo_bits = struct.pack("<1Q", 0)
vals = b"\x00\x00\x00"
open(p, "wb").write(hdr + pot_off + bk_map + dense_bk + dense_off + hi_bits + sel0 + lo_bits + vals)
'
expect_fail "[4] Negative check (forged n=0 / dense_off=[0,0] PoC — must fail):" "$TMP/forged_n0.ecert"

# T0-2: spoof bk_map without matching dense_bk: MUST FAIL!
cp "$CERT" "$TMP/bad_bkmap.ecert"
python3 -c '
import struct
p = "'"$TMP/bad_bkmap.ecert"'"
d = bytearray(open(p, "rb").read())
w = struct.unpack_from("<Q", d, 8)[0]
bk_off = 15 * 8 + (w + 1) * 8
d[bk_off:bk_off+4] = struct.pack("<I", 1)
open(p, "wb").write(d)
'
expect_fail "[5] Negative check (bk_map <-> dense_bk mismatch — must fail):" "$TMP/bad_bkmap.ecert"

# T0-2: corrupt sel0 checkpoint: MUST FAIL!
cp "$CERT" "$TMP/bad_sel0.ecert"
python3 -c '
import struct
p = "'"$TMP/bad_sel0.ecert"'"
d = bytearray(open(p, "rb").read())
hdr = struct.unpack_from("<15Q", d, 0)
w, n_nonempty, hi_len = hdr[1], hdr[9], hdr[11]
sel_off = 15 * 8 + (w + 1) * 8 + (1 << (2 * w)) * 4 + n_nonempty * 4 + (n_nonempty + 1) * 8 + hi_len * 8
v = struct.unpack_from("<Q", d, sel_off)[0]
struct.pack_into("<Q", d, sel_off, v + 1)
open(p, "wb").write(d)
'
expect_fail "[6] Negative check (corrupted sel0 checkpoint — must fail):" "$TMP/bad_sel0.ecert"

# T0-3: negative R in header or invalid w: MUST FAIL!
cp "$CERT" "$TMP/neg_r.ecert"
python3 -c '
import struct
p = "'"$TMP/neg_r.ecert"'"
d = bytearray(open(p, "rb").read())
struct.pack_into("<q", d, 40, -1)
open(p, "wb").write(d)
'
expect_fail "[7] Negative check (negative R in header — must fail):" "$TMP/neg_r.ecert"

# T0-3: 128-to-64-bit wraparound attempt via huge pot_off[0] so U_s * 2^(w+1) wraps mod 2^64: MUST FAIL!
cp "$CERT32" "$TMP/wrap128.ecert"
python3 -c '
import struct
p = "'"$TMP/wrap128.ecert"'"
d = bytearray(open(p, "rb").read())
# Set pot_m = 0 and pot_off[0] = 2^62 (so at start states k=0, num ~ -2^66, negative in i128)
struct.pack_into("<q", d, 7 * 8, 0)
struct.pack_into("<q", d, 15 * 8, 1 << 62)
open(p, "wb").write(d)
'
expect_fail "[8] Negative check (128-bit potential wraparound attempt — must fail):" "$TMP/wrap128.ecert"

echo "ALL CHECKER TESTS PASSED."
