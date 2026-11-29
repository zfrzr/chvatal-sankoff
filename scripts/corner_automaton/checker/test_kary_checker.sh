#!/usr/bin/env bash
set -euo pipefail
DIR="$(cd "$(dirname "$0")" && pwd)"
SOLVER="$DIR/../corner-kary/target/release/corner-kary"
if [[ ! -x "$SOLVER" ]]; then
    (cd "$DIR/../corner-kary" && cargo build --release)
fi
TMP="/tmp/kary_checker_test_$$"
mkdir -p "$TMP"
trap 'rm -rf "$TMP"' EXIT

CHECKER="$TMP/corner_kary_checker"
g++ -O2 -fopenmp -fsanitize=undefined,address -std=c++17 -o "$CHECKER" "$DIR/corner_kary_checker.cpp"

for K in 3 4; do
  CERT="$TMP/k${K}w4.kcert"
  CERT="$CERT" WORK_DIR="$TMP/bfs_${K}" "$SOLVER" "$K" 4 30 1e-8 >/dev/null 2>&1
  echo "[k=$K] Positive check (w=4, VBITS=24):"
  "$CHECKER" "$CERT"

  CERT20="$TMP/k${K}w3_v20.kcert"
  VBITS=20 CERT="$CERT20" WORK_DIR="$TMP/bfs20_${K}" "$SOLVER" "$K" 3 24 1e-7 >/dev/null 2>&1
  echo "[k=$K] Positive check (w=3, VBITS=20 tail-read check):"
  "$CHECKER" "$CERT20"

  # Corrupt R in header by +1 (offset 40..48): MUST FAIL
  cp "$CERT" "$TMP/bad_r_${K}.kcert"
  python3 -c '
p = "'"$TMP/bad_r_${K}.kcert"'"
d = bytearray(open(p, "rb").read())
r = int.from_bytes(d[40:48], "little", signed=True)
d[40:48] = (r + 1).to_bytes(8, "little", signed=True)
open(p, "wb").write(d)
'
  if "$CHECKER" "$TMP/bad_r_${K}.kcert" 2>/dev/null; then
    echo "ERROR: checker accepted R+1 for k=$K!" >&2; exit 1
  else
    echo "  [k=$K] correctly rejected R+1."
  fi

  # Corrupt K_bound in header by -1 (offset 48..56): MUST FAIL
  cp "$CERT" "$TMP/bad_k_${K}.kcert"
  python3 -c '
p = "'"$TMP/bad_k_${K}.kcert"'"
d = bytearray(open(p, "rb").read())
kb = int.from_bytes(d[48:56], "little", signed=True)
d[48:56] = (kb - 1).to_bytes(8, "little", signed=True)
open(p, "wb").write(d)
'
  if "$CHECKER" "$TMP/bad_k_${K}.kcert" 2>/dev/null; then
    echo "ERROR: checker accepted K-1 for k=$K!" >&2; exit 1
  else
    echo "  [k=$K] correctly rejected K-1."
  fi

  # Corrupt potential byte near end: MUST FAIL
  cp "$CERT" "$TMP/bad_u_${K}.kcert"
  python3 -c '
p = "'"$TMP/bad_u_${K}.kcert"'"
d = bytearray(open(p, "rb").read())
d[-10] ^= 0xFF
open(p, "wb").write(d)
'
  if "$CHECKER" "$TMP/bad_u_${K}.kcert" 2>/dev/null; then
    echo "ERROR: checker accepted corrupted potential for k=$K!" >&2; exit 1
  else
    echo "  [k=$K] correctly rejected corrupted potential."
  fi

  # Negative R in header: MUST FAIL
  cp "$CERT" "$TMP/neg_r_${K}.kcert"
  python3 -c '
import struct
p = "'"$TMP/neg_r_${K}.kcert"'"
d = bytearray(open(p, "rb").read())
struct.pack_into("<q", d, 40, -1)
open(p, "wb").write(d)
'
  if "$CHECKER" "$TMP/neg_r_${K}.kcert" 2>/dev/null; then
    echo "ERROR: checker accepted negative R for k=$K!" >&2; exit 1
  else
    echo "  [k=$K] correctly rejected negative R."
  fi

  # Out-of-range w (e.g., w=9 for k=4 or w=11 for k=3, overflowing 32-bit str_rank): MUST FAIL
  cp "$CERT" "$TMP/bad_w_${K}.kcert"
  python3 -c '
import struct
p = "'"$TMP/bad_w_${K}.kcert"'"
d = bytearray(open(p, "rb").read())
bad_w = 11 if '"$K"' == 3 else 9
struct.pack_into("<I", d, 12, bad_w)
open(p, "wb").write(d)
'
  if "$CHECKER" "$TMP/bad_w_${K}.kcert" 2>/dev/null; then
    echo "ERROR: checker accepted out-of-range w for k=$K!" >&2; exit 1
  else
    echo "  [k=$K] correctly rejected out-of-range w."
  fi
done
echo "ALL K-ARY CHECKER TESTS PASSED."
