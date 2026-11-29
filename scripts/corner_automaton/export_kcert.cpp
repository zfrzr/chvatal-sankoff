// Export a verified `.kcert` certificate (from `corner-kary`) into `(PREFIX.states.u64, PREFIX.W.u64)`
// in the exact `canonK` 2-bit representation expected by `Stats/Sequences/CornerAutomaton/KaryFast.lean`.
//
// Build: g++ -O3 -march=native -fopenmp -std=c++17 -o export_kcert export_kcert.cpp
// Usage: ./export_kcert CERT_FILE OUT_PREFIX
#include <bits/stdc++.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <omp.h>
using namespace std;

static constexpr uint64_t CERT_MAGIC = 0x4b43524e43525431ULL; // "KCRNCRT1"

struct ArmInfo {
    uint16_t dv, dh;
    uint8_t sv, diff, lx, ly, off_idx;
};

struct IndepGeo {
    uint32_t k, w, mask, m_arms;
    vector<ArmInfo> arms;
    vector<uint32_t> arm_rank_tbl;
    vector<uint8_t> pop, lead1s;

    IndepGeo(uint32_t k_, uint32_t w_)
        : k(k_), w(w_), mask((1u << w_) - 1u), pop(1u << w_), lead1s(1u << w_) {
        uint32_t n = 1u << w;
        vector<vector<uint16_t>> by_pop(w + 1);
        for (uint32_t d = 0; d < n; d++) {
            uint32_t p = (uint32_t)__builtin_popcount(d);
            pop[d] = (uint8_t)p;
            uint32_t l = 0;
            while (l < w && ((d >> l) & 1u)) l++;
            lead1s[d] = (uint8_t)l;
            by_pop[p].push_back((uint16_t)d);
        }
        arm_rank_tbl.assign((size_t)n * n, UINT32_MAX);
        for (uint32_t sv = 0; sv <= w; sv++) {
            for (uint16_t dv : by_pop[sv]) {
                for (uint16_t dh : by_pop[sv]) {
                    uint32_t ar = (uint32_t)arms.size();
                    arm_rank_tbl[((size_t)dv << w) | dh] = ar;
                    arms.push_back({dv, dh, (uint8_t)sv, 0, lead1s[dv], lead1s[dh], (uint8_t)(2 * sv)});
                }
            }
            if (sv < w) {
                for (uint16_t dv : by_pop[sv]) {
                    for (uint16_t dh : by_pop[sv + 1]) {
                        uint32_t ar = (uint32_t)arms.size();
                        arm_rank_tbl[((size_t)dv << w) | dh] = ar;
                        arms.push_back({dv, dh, (uint8_t)sv, 1, lead1s[dv], lead1s[dh], (uint8_t)(2 * sv + 1)});
                    }
                }
            }
        }
        m_arms = (uint32_t)arms.size();
    }

    inline pair<uint32_t, uint32_t> row_step_scalar(uint32_t letter, const uint8_t *t, uint32_t d) const {
        int Tp = 0, Rp = 0;
        uint32_t nd = 0;
        for (uint32_t j = 0; j < w; j++) {
            int dj = (int)((d >> j) & 1u);
            int Tc = Tp + dj;
            int Rc = Rp;
            if (Tc > Rc) Rc = Tc;
            int diag = Tp + ((uint32_t)t[j] == letter ? 1 : 0);
            if (diag > Rc) Rc = diag;
            if (Rc > Rp) nd |= (1u << j);
            Tp = Tc;
            Rp = Rc;
        }
        return {nd, (uint32_t)(Rp - Tp)};
    }

    inline uint32_t canon_str_rank(const uint8_t *x, const uint8_t *y, uint32_t lx, uint32_t ly) const {
        int mp[4] = {-1, -1, -1, -1};
        int nxt = 0;
        uint32_t val = 0;
        bool first = true;
        for (uint32_t i = lx; i < w; i++) {
            int m = mp[x[i]];
            if (m < 0) m = mp[x[i]] = nxt++;
            if (first) first = false;
            else val = val * k + (uint32_t)m;
        }
        for (uint32_t j = ly; j < w; j++) {
            int m = mp[y[j]];
            if (m < 0) m = mp[y[j]] = nxt++;
            if (first) first = false;
            else val = val * k + (uint32_t)m;
        }
        return val;
    }

    inline pair<uint32_t, uint32_t> pack_canon(const uint8_t *x, const uint8_t *y, uint32_t dv, uint32_t dh) const {
        uint8_t sv = pop[dv], sh = pop[dh];
        if (sv < sh) {
            return {arm_rank_tbl[((size_t)dv << w) | dh], canon_str_rank(x, y, lead1s[dv], lead1s[dh])};
        } else if (sv > sh) {
            return {arm_rank_tbl[((size_t)dh << w) | dv], canon_str_rank(y, x, lead1s[dh], lead1s[dv])};
        } else {
            uint32_t arA = arm_rank_tbl[((size_t)dv << w) | dh];
            uint32_t srA = canon_str_rank(x, y, lead1s[dv], lead1s[dh]);
            uint64_t kA = ((uint64_t)arA << 32) | srA;
            uint32_t arB = arm_rank_tbl[((size_t)dh << w) | dv];
            uint32_t srB = canon_str_rank(y, x, lead1s[dh], lead1s[dv]);
            uint64_t kB = ((uint64_t)arB << 32) | srB;
            return kA <= kB ? make_pair(arA, srA) : make_pair(arB, srB);
        }
    }

    inline void unpack_str(uint32_t sr, uint32_t lx, uint32_t ly, uint8_t *x, uint8_t *y) const {
        for (uint32_t i = 0; i < w; i++) { x[i] = 0; y[i] = 0; }
        uint32_t m = (w - lx) + (w - ly);
        if (m <= 1) return;
        uint32_t rem = sr;
        uint32_t left = m - 1;
        for (int j = (int)w - 1; j >= (int)ly && left > 0; j--) {
            y[j] = (uint8_t)(rem % k); rem /= k; left--;
        }
        for (int i = (int)w - 1; i >= (int)lx && left > 0; i--) {
            x[i] = (uint8_t)(rem % k); rem /= k; left--;
        }
    }

    // Exact KaryFast.lean `canonK`: returns (cdv, cdh, cx2b, cy2b)
    static inline uint32_t perm_get(uint32_t p, uint32_t a) { return (p >> (2 * a)) & 3u; }
    static inline uint32_t swap_val(uint32_t u, uint32_t v, uint32_t c) {
        return (c == u) ? v : ((c == v) ? u : c);
    }
    static inline uint32_t swap_out(uint32_t u, uint32_t v, uint32_t p) {
        uint32_t p0 = swap_val(u, v, p & 3u);
        uint32_t p1 = swap_val(u, v, (p >> 2) & 3u);
        uint32_t p2 = swap_val(u, v, (p >> 4) & 3u);
        uint32_t p3 = swap_val(u, v, (p >> 6) & 3u);
        return p0 + 4u * (p1 + 4u * (p2 + 4u * p3));
    }
    inline void scan_all(uint32_t n, uint32_t t, uint32_t &p, uint32_t &nxt) const {
        for (uint32_t i = 0; i < n; i++) {
            uint32_t a = t & 3u;
            uint32_t v = perm_get(p, a);
            if (!(v < nxt) && v < k && nxt < k) {
                p = swap_out(v, nxt, p);
                nxt++;
            }
            t >>= 2;
        }
    }
    inline void scan_active(uint32_t n, uint32_t t, uint32_t d, uint32_t &p, uint32_t &nxt) const {
        for (uint32_t i = 0; i < n; i++) {
            if (d & 1u) { t >>= 2; d >>= 1; }
            else { scan_all(n - i, t, p, nxt); return; }
        }
    }
    static inline uint32_t apply_perm_all(uint32_t p, uint32_t n, uint32_t t) {
        uint32_t res = 0;
        for (uint32_t i = 0; i < n; i++) {
            res |= perm_get(p, (t >> (2 * i)) & 3u) << (2 * i);
        }
        return res;
    }
    static inline uint32_t apply_perm_zero(uint32_t p, uint32_t n, uint32_t t, uint32_t d) {
        uint32_t i = 0;
        while (i < n && ((d >> i) & 1u)) i++;
        return apply_perm_all(p, n - i, t >> (2 * i)) << (2 * i);
    }
    inline pair<uint32_t, uint32_t> canon_pair_lean(uint32_t x, uint32_t y, uint32_t dv, uint32_t dh) const {
        uint32_t p = 228u, nxt = 0u;
        scan_active(w, x, dv, p, nxt);
        scan_active(w, y, dh, p, nxt);
        return {apply_perm_zero(p, w, x, dv), apply_perm_zero(p, w, y, dh)};
    }
    inline tuple<uint32_t, uint32_t, uint32_t, uint32_t> canon_lean(
            uint32_t x, uint32_t y, uint32_t dv, uint32_t dh) const {
        if (dv < dh) {
            auto [cx, cy] = canon_pair_lean(x, y, dv, dh);
            return {dv, dh, cx, cy};
        } else if (dh < dv) {
            auto [cy, cx] = canon_pair_lean(y, x, dh, dv);
            return {dh, dv, cy, cx};
        } else {
            auto [x1, y1] = canon_pair_lean(x, y, dv, dh);
            auto [y2, x2] = canon_pair_lean(y, x, dh, dv);
            if (x1 < y2 || (x1 == y2 && y1 <= x2)) return {dv, dh, x1, y1};
            else return {dh, dv, y2, x2};
        }
    }
};

static inline uint64_t read_u64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static inline int64_t read_i64(const uint8_t *p) { int64_t v; memcpy(&v, p, 8); return v; }
static inline uint32_t read_u32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }

static inline uint64_t get_packed_val(const uint8_t *vals, size_t val_bytes, uint32_t vbits, uint64_t mask, uint64_t idx) {
    if (vbits == 24) {
        const uint8_t *p = vals + idx * 3;
        return (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16);
    }
    uint64_t bit = idx * vbits;
    size_t byte_off = (size_t)(bit >> 3);
    uint64_t word = 0;
    if (byte_off + 8 <= val_bytes) {
        memcpy(&word, vals + byte_off, 8);
    } else if (byte_off < val_bytes) {
        memcpy(&word, vals + byte_off, val_bytes - byte_off);
    }
    return (word >> (bit & 7)) & mask;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s CERT_FILE OUT_PREFIX\n", argv[0]);
        return 1;
    }
    int fd = open(argv[1], O_RDONLY);
    if (fd < 0) { perror("open"); return 1; }
    struct stat st;
    if (fstat(fd, &st) != 0) { perror("fstat"); close(fd); return 1; }
    if (!S_ISREG(st.st_mode) || st.st_size < 64) {
        close(fd);
        fprintf(stderr, "FAIL: certificate file too small or not a regular file\n");
        return 1;
    }
    size_t fsize = (size_t)st.st_size;
    const uint8_t *base = (const uint8_t *)mmap(nullptr, fsize, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    if (base == MAP_FAILED) { perror("mmap"); return 1; }

    size_t pos = 0;
    auto need = [&](size_t n) {
        if (n > fsize - pos) {
            fprintf(stderr, "FAIL: truncated certificate file\n");
            exit(1);
        }
    };
    need(64);
    if (read_u64(base + pos) != CERT_MAGIC) { fprintf(stderr, "FAIL: bad magic\n"); return 1; }
    pos += 8;
    uint32_t k = read_u32(base + pos); pos += 4;
    uint32_t w = read_u32(base + pos); pos += 4;
    uint32_t vbits = read_u32(base + pos); pos += 4;
    uint32_t m_arms = read_u32(base + pos); pos += 4;
    uint64_t n_states = read_u64(base + pos); pos += 8;
    int64_t S = read_i64(base + pos); pos += 8;
    int64_t R = read_i64(base + pos); pos += 8;
    int64_t K_bound = read_i64(base + pos); pos += 8;
    int64_t pot_m = read_i64(base + pos); pos += 8;

    bool w_ok = (w >= 1) && ((k == 2 && w <= 12) || (k == 3 && w <= 10) || (k == 4 && w <= 8));
    if (k < 2 || k > 4 || !w_ok || vbits < 16 || vbits > 32 || n_states == 0 || S <= 0 || R < 0 || K_bound < 0) {
        fprintf(stderr, "FAIL: invalid header parameters\n");
        return 1;
    }

    IndepGeo g(k, w);
    if (m_arms != g.m_arms) {
        fprintf(stderr, "FAIL: m_arms mismatch (%u vs %u)\n", m_arms, g.m_arms);
        return 1;
    }
    uint32_t noff = 2 * w + 1;
    need((size_t)noff * 8);
    vector<int64_t> pot_off(noff);
    for (uint32_t i = 0; i < noff; i++) { pot_off[i] = read_i64(base + pos); pos += 8; }
    need(((size_t)m_arms + 1) * 8);
    const uint8_t *bucket_off_bytes = base + pos; pos += ((size_t)m_arms + 1) * 8;
    auto bucket_off_at = [&](size_t idx) -> uint64_t { return read_u64(bucket_off_bytes + idx * 8); };
    if (bucket_off_at(0) != 0 || bucket_off_at(m_arms) != n_states) {
        fprintf(stderr, "FAIL: bad bucket_off endpoints\n");
        return 1;
    }
    if (n_states > (uint64_t)((fsize - pos) / 4)) {
        fprintf(stderr, "FAIL: n_states overflows file size\n");
        return 1;
    }
    need((size_t)n_states * 4);
    const uint8_t *str_ranks_bytes = base + pos; pos += (size_t)n_states * 4;
    auto str_rank_at = [&](uint64_t idx) -> uint32_t { return read_u32(str_ranks_bytes + (size_t)idx * 4); };
    size_t val_bytes = (size_t)(((unsigned __int128)n_states * vbits + 7) / 8);
    need(val_bytes);
    const uint8_t *vals_packed = base + pos; pos += val_bytes;
    if (pos != fsize) {
        fprintf(stderr, "FAIL: trailing bytes in certificate\n");
        return 1;
    }
    uint64_t vmask = (vbits == 32) ? 0xFFFFFFFFULL : ((1ULL << vbits) - 1ULL);

    for (uint32_t ar = 0; ar < m_arms; ar++) {
        uint64_t a = bucket_off_at(ar), b = bucket_off_at(ar + 1);
        if (a > b || b > n_states) { fprintf(stderr, "FAIL: bad bucket_off\n"); return 1; }
        for (uint64_t i = a + 1; i < b; i++) {
            if (str_rank_at(i - 1) >= str_rank_at(i)) { fprintf(stderr, "FAIL: str_ranks not strictly sorted\n"); return 1; }
        }
    }

    auto find_state = [&](uint32_t ar, uint32_t sr) -> int64_t {
        if (ar >= m_arms) return -1;
        uint64_t lo = bucket_off_at(ar), hi = bucket_off_at(ar + 1);
        while (lo < hi) {
            uint64_t mid = lo + ((hi - lo) >> 1);
            uint32_t v = str_rank_at(mid);
            if (v == sr) return (int64_t)mid;
            if (v < sr) lo = mid + 1;
            else hi = mid;
        }
        return -1;
    };

    {
        vector<array<uint8_t, 12>> x_list;
        array<uint8_t, 12> cur{};
        function<void(uint32_t, uint32_t)> dfs = [&](uint32_t idx, uint32_t used) {
            if (idx == w) { x_list.push_back(cur); return; }
            uint32_t lim = min(used + 1, k);
            for (uint32_t c = 0; c < lim; c++) {
                cur[idx] = (uint8_t)c;
                dfs(idx + 1, max(used, c + 1));
            }
        };
        dfs(0, 0);
        uint64_t y_tot = 1;
        for (uint32_t j = 0; j < w; j++) y_tot *= k;
        atomic<uint64_t> missing_starts{0};
        #pragma omp parallel for schedule(dynamic, 16)
        for (size_t xi = 0; xi < x_list.size(); xi++) {
            uint8_t y[12];
            for (uint64_t yi = 0; yi < y_tot; yi++) {
                uint64_t tmp = yi;
                for (uint32_t j = 0; j < w; j++) { y[j] = (uint8_t)(tmp % k); tmp /= k; }
                auto [ar, sr] = g.pack_canon(x_list[xi].data(), y, 0, 0);
                if (find_state(ar, sr) < 0) missing_starts++;
            }
        }
        if (missing_starts.load() > 0) {
            fprintf(stderr, "FAIL: %llu missing start states\n", (unsigned long long)missing_starts.load());
            return 1;
        }
    }

    const uint64_t P = 1ULL << w;
    vector<uint64_t> out_states(n_states);
    vector<int64_t> raw_U(n_states);
    vector<uint8_t> out_mv(n_states);
    int64_t min_U = INT64_MAX;

    #pragma omp parallel for schedule(dynamic, 16) reduction(min:min_U)
    for (uint32_t ar = 0; ar < m_arms; ar++) {
        const ArmInfo &ai = g.arms[ar];
        uint64_t lo = bucket_off_at(ar), hi = bucket_off_at(ar + 1);
        uint8_t x[12], y[12], cx[12], cy[12], nx[12], ny[12];
        for (uint64_t idx = lo; idx < hi; idx++) {
            uint32_t sr = str_rank_at(idx);
            g.unpack_str(sr, ai.lx, ai.ly, x, y);
            auto [car, csr] = g.pack_canon(x, y, ai.dv, ai.dh);
            if (car != ar || csr != sr) {
                fprintf(stderr, "FATAL: non-canonical state at idx %llu\n", (unsigned long long)idx);
                exit(1);
            }
            uint32_t x2b = 0, y2b = 0;
            for (uint32_t i = 0; i < w; i++) {
                x2b |= (uint32_t)x[i] << (2 * i);
                y2b |= (uint32_t)y[i] << (2 * i);
            }
            __int128 U_128 = (__int128)pot_off[ai.off_idx] + (__int128)pot_m * (__int128)get_packed_val(vals_packed, val_bytes, vbits, vmask, idx);
            if (U_128 < 0 || U_128 > (__int128)K_bound || U_128 > ((__int128)1 << 61)) {
                fprintf(stderr, "FATAL: out-of-bounds potential at idx %llu\n", (unsigned long long)idx);
                exit(1);
            }
            int64_t U_s = (int64_t)U_128;
            if (U_s < min_U) min_U = U_s;
            raw_U[idx] = U_s;

            auto [cdv, cdh, cx2b, cy2b] = g.canon_lean(x2b, y2b, ai.dv, ai.dh);
            uint64_t keyA = (uint64_t)cdv + P * ((uint64_t)cdh + P * (uint64_t)cx2b);
            out_states[idx] = (keyA << (2 * w)) | (uint64_t)cy2b;

            for (uint32_t i = 0; i < w; i++) {
                cx[i] = (uint8_t)((cx2b >> (2 * i)) & 3u);
                cy[i] = (uint8_t)((cy2b >> (2 * i)) & 3u);
            }

            uint8_t best_mv = 0;
            for (int mv = 1; mv <= 2 && best_mv == 0; mv++) {
                if (mv == 1) {
                    uint32_t dv0 = cdv & 1u;
                    bool ok = true;
                    __int128 sumU = 0;
                    for (uint32_t b = 0; b < k; b++) {
                        auto [ndh, dc] = g.row_step_scalar(b, cy, cdh);
                        uint32_t ndv = (cdv >> 1) | (dc << (w - 1));
                        for (uint32_t i = 0; i + 1 < w; i++) nx[i] = cx[i + 1];
                        nx[w - 1] = (uint8_t)b;
                        auto [nar, nsr] = g.pack_canon(nx, cy, ndv, ndh);
                        int64_t slot = find_state(nar, nsr);
                        if (slot < 0) { ok = false; break; }
                        sumU += (__int128)pot_off[g.arms[nar].off_idx]
                              + (__int128)pot_m * (__int128)get_packed_val(vals_packed, val_bytes, vbits, vmask, (uint64_t)slot);
                    }
                    if (ok && (__int128)k * ((__int128)U_s + (__int128)R) <= (__int128)k * (__int128)S * (__int128)dv0 + sumU) {
                        best_mv = 1;
                    }
                } else {
                    uint32_t dh0 = cdh & 1u;
                    bool ok = true;
                    __int128 sumU = 0;
                    for (uint32_t b = 0; b < k; b++) {
                        auto [ndv, dc] = g.row_step_scalar(b, cx, cdv);
                        uint32_t ndh = (cdh >> 1) | (dc << (w - 1));
                        for (uint32_t i = 0; i + 1 < w; i++) ny[i] = cy[i + 1];
                        ny[w - 1] = (uint8_t)b;
                        auto [nar, nsr] = g.pack_canon(cx, ny, ndv, ndh);
                        int64_t slot = find_state(nar, nsr);
                        if (slot < 0) { ok = false; break; }
                        sumU += (__int128)pot_off[g.arms[nar].off_idx]
                              + (__int128)pot_m * (__int128)get_packed_val(vals_packed, val_bytes, vbits, vmask, (uint64_t)slot);
                    }
                    if (ok && (__int128)k * ((__int128)U_s + (__int128)R) <= (__int128)k * (__int128)S * (__int128)dh0 + sumU) {
                        best_mv = 2;
                    }
                }
            }
            if (best_mv == 0) {
                fprintf(stderr, "FATAL: dead state at idx %llu\n", (unsigned long long)idx);
                exit(1);
            }
            out_mv[idx] = best_mv;
        }
    }

    vector<uint64_t> out_W(n_states);
    uint64_t max_U = 0;
    for (uint64_t i = 0; i < n_states; i++) {
        uint64_t u = (uint64_t)(raw_U[i] - min_U);
        if (u > max_U) max_U = u;
        out_W[i] = (u << 2) | (uint64_t)out_mv[i];
    }

    string prefix = argv[2];
    FILE *fs = fopen((prefix + ".states.u64").c_str(), "wb");
    fwrite(out_states.data(), sizeof(uint64_t), n_states, fs);
    fclose(fs);
    FILE *fw = fopen((prefix + ".W.u64").c_str(), "wb");
    fwrite(out_W.data(), sizeof(uint64_t), n_states, fw);
    fclose(fw);

    printf("EXPORTED %s: k=%u W=%u (w=%u) states=%llu S=%lld R=%lld K=%llu\n",
           prefix.c_str(), k, 2 * w, w, (unsigned long long)n_states,
           (long long)S, (long long)R, (unsigned long long)max_U);
    return 0;
}
