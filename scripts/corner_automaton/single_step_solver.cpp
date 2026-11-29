// Single-step Balanced Corner Automaton solver for Lean 4 certificate generation.
//
// Uses the EXACT Klein-4 + Lead1s canonicalization (`canon3`) of `Stats/Sequences/CornerAutomaton/Fast.lean`:
//   - State: `(x, y, dv, dh)` of leg length `w` (`W = 2*w`), with `|popcount(dv) - popcount(dh)| <= 1`.
//   - Canonical tuple `(cdv, cdh, cx, cy)` has `cdv <= cdh` and packed key
//       `key = (keyA << w) | cy` where `keyA = cdv + P * (cdh + P * cx)`, `P = 2^w`.
//   - Moves:
//       - `pop(dv) == pop(dh)`: choose best of `DOWN (mv=1)` and `RIGHT (mv=2)`.
//       - `pop(dv) <  pop(dh)`: forced `RIGHT (mv=2)`.
//       - `pop(dv) >  pop(dh)`: forced `DOWN  (mv=1)`.
//   - Exact certificate inequality (every state `s`):
//       `2 * (U[s] + R) <= S * rew + U[c0] + U[c1]`, with `U[s] >= 0` and `K = max(U)`.
//
// Build: g++ -O3 -march=native -fopenmp -std=c++17 -o single_step_solver single_step_solver.cpp
// Usage: ./single_step_solver W_HALF LOG2_S OUT_PREFIX [TOL=1e-9]
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

struct CornerGeo {
    uint32_t w, P, mask, H;
    CornerGeo(uint32_t w_) : w(w_), P(1u << w_), mask((1u << w_) - 1u), H(1u << (w_ - 1u)) {}

    inline pair<uint32_t, uint32_t> row_step(uint32_t b, uint32_t t, uint32_t d) const {
        uint32_t m = (b ? t : (mask - t));
        uint32_t v = mask - d;
        uint32_t u = v & m;
        uint32_t y = v + u;
        uint32_t nd = mask - ((y | (v - u)) & mask);
        uint32_t dc = y >> w;
        return {nd, dc};
    }

    inline uint32_t erase_l1(uint32_t t, uint32_t d) const {
        return t - (t & ((d ^ (d + 1u)) >> 1));
    }

    inline uint32_t best_xy(uint32_t x, uint32_t y, uint32_t dv, uint32_t dh) const {
        uint32_t a = (erase_l1(x, dv) << w) | erase_l1(y, dh);
        uint32_t b = (erase_l1(mask - x, dv) << w) | erase_l1(mask - y, dh);
        return min(a, b);
    }

    // Matches `canon3` in `Stats/Sequences/CornerAutomaton/Fast.lean` bit-for-bit!
    // Packed as: key = (keyA << w) | cy, where keyA = cdv + P * (cdh + P * cx).
    inline uint64_t canon_key(uint32_t x, uint32_t y, uint32_t dv, uint32_t dh) const {
        uint32_t cdv, cdh, cxy;
        if (dv < dh) {
            cdv = dv; cdh = dh; cxy = best_xy(x, y, dv, dh);
        } else if (dh < dv) {
            cdv = dh; cdh = dv; cxy = best_xy(y, x, dh, dv);
        } else {
            cdv = dv; cdh = dh; cxy = min(best_xy(x, y, dv, dh), best_xy(y, x, dh, dv));
        }
        uint64_t cx = cxy >> w;
        uint64_t cy = cxy & mask;
        uint64_t keyA = (uint64_t)cdv + (uint64_t)P * ((uint64_t)cdh + (uint64_t)P * cx);
        return (keyA << w) | cy;
    }

    inline tuple<uint32_t, uint32_t, uint32_t, uint32_t> unpack(uint64_t key) const {
        uint32_t y = (uint32_t)(key & mask);
        uint64_t keyA = key >> w;
        uint32_t dv = (uint32_t)(keyA & mask);
        uint32_t dh = (uint32_t)((keyA >> w) & mask);
        uint32_t x  = (uint32_t)(keyA >> (2 * w));
        return {x, y, dv, dh};
    }

    inline pair<uint64_t, uint64_t> step_down(uint32_t x, uint32_t y, uint32_t dv, uint32_t dh) const {
        auto [ndh0, dc0] = row_step(0, y, dh);
        uint64_t c0 = canon_key(x >> 1, y, (dv >> 1) | (dc0 << (w - 1)), ndh0);
        auto [ndh1, dc1] = row_step(1, y, dh);
        uint64_t c1 = canon_key((x >> 1) | H, y, (dv >> 1) | (dc1 << (w - 1)), ndh1);
        return {c0, c1};
    }

    inline pair<uint64_t, uint64_t> step_right(uint32_t x, uint32_t y, uint32_t dv, uint32_t dh) const {
        auto [ndv0, dc0] = row_step(0, x, dv);
        uint64_t c0 = canon_key(x, y >> 1, ndv0, (dh >> 1) | (dc0 << (w - 1)));
        auto [ndv1, dc1] = row_step(1, x, dv);
        uint64_t c1 = canon_key(x, (y >> 1) | H, ndv1, (dh >> 1) | (dc1 << (w - 1)));
        return {c0, c1};
    }
};

// Fast flat open-addressed hash table for BFS + O(1) lookup (power-of-two capacity)
struct FlatMap {
    vector<uint64_t> keys;
    vector<uint32_t> vals;
    uint64_t mask = 0;

    static inline uint64_t mix(uint64_t k) {
        k ^= k >> 30; k *= 0xbf58476d1ce4e5b9ULL;
        k ^= k >> 27; k *= 0x94d049bb133111ebULL;
        k ^= k >> 31;
        return k;
    }

    void build(const vector<uint64_t> &sorted_keys) {
        size_t cap = 1;
        while (cap < sorted_keys.size() * 2 + 16) cap <<= 1;
        keys.assign(cap, UINT64_MAX);
        vals.assign(cap, UINT32_MAX);
        mask = cap - 1;
        for (uint32_t i = 0; i < sorted_keys.size(); i++) {
            uint64_t k = sorted_keys[i];
            size_t pos = mix(k) & mask;
            while (keys[pos] != UINT64_MAX) pos = (pos + 1) & mask;
            keys[pos] = k;
            vals[pos] = i;
        }
    }

    inline uint32_t find(uint64_t k) const {
        size_t pos = mix(k) & mask;
        while (true) {
            uint64_t cur = keys[pos];
            if (cur == k) return vals[pos];
            if (cur == UINT64_MAX) return UINT32_MAX;
            pos = (pos + 1) & mask;
        }
    }
};

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s W_HALF LOG2_S OUT_PREFIX [TOL=1e-9]\n", argv[0]);
        return 1;
    }
    uint32_t w = (uint32_t)atoi(argv[1]);
    uint32_t log_s = (uint32_t)atoi(argv[2]);
    string prefix = argv[3];
    double tol = (argc >= 5) ? atof(argv[4]) : 1e-9;
    const int64_t S = 1LL << log_s;
    double t0 = omp_get_wtime();

    CornerGeo g(w);

    // 1. Parallel level-by-level BFS over reachable single-step states (|pop(dv) - pop(dh)| <= 1)
    vector<uint64_t> seen, front;
    {
        vector<uint64_t> init;
        init.reserve((size_t)g.P * g.P);
        for (uint32_t x = 0; x < g.P; x++)
            for (uint32_t y = 0; y < g.P; y++)
                init.push_back(g.canon_key(x, y, 0, 0));
        sort(init.begin(), init.end());
        init.erase(unique(init.begin(), init.end()), init.end());
        seen = init;
        front = std::move(init);
    }

    int nt = omp_get_max_threads();
    int level = 0;
    while (!front.empty()) {
        level++;
        vector<vector<uint64_t>> tbufs(nt);
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            auto &buf = tbufs[tid];
            #pragma omp for schedule(static)
            for (size_t i = 0; i < front.size(); i++) {
                auto [x, y, dv, dh] = g.unpack(front[i]);
                int sv = __builtin_popcount(dv);
                int sh = __builtin_popcount(dh);
                if (sv >= sh) {
                    auto [c0, c1] = g.step_down(x, y, dv, dh);
                    buf.push_back(c0); buf.push_back(c1);
                }
                if (sh >= sv) {
                    auto [c0, c1] = g.step_right(x, y, dv, dh);
                    buf.push_back(c0); buf.push_back(c1);
                }
            }
            sort(buf.begin(), buf.end());
            buf.erase(unique(buf.begin(), buf.end()), buf.end());
        }
        // Merge thread buffers
        size_t tot = 0;
        for (auto &b : tbufs) tot += b.size();
        vector<uint64_t> cand;
        cand.reserve(tot);
        for (auto &b : tbufs) {
            cand.insert(cand.end(), b.begin(), b.end());
            vector<uint64_t>().swap(b);
        }
        sort(cand.begin(), cand.end());
        cand.erase(unique(cand.begin(), cand.end()), cand.end());

        vector<uint64_t> nf;
        size_t i = 0, j = 0;
        while (i < cand.size() && j < seen.size()) {
            if (cand[i] < seen[j]) { nf.push_back(cand[i++]); }
            else if (cand[i] == seen[j]) { i++; j++; }
            else { j++; }
        }
        while (i < cand.size()) nf.push_back(cand[i++]);
        if (!nf.empty()) {
            vector<uint64_t> merged(seen.size() + nf.size());
            std::merge(seen.begin(), seen.end(), nf.begin(), nf.end(), merged.begin());
            seen.swap(merged);
        }
        front.swap(nf);
    }
    const size_t N = seen.size();
    fprintf(stderr, "BFS W=%u (w=%u): states=%zu levels=%d (%.2fs)\n", 2 * w, w, N, level, omp_get_wtime() - t0);

    // 2. Build O(1) lookup table + precompute successors for ultra-fast VI
    FlatMap fm;
    fm.build(seen);

    // Store for each state:
    //   kind: 0 = balanced (both DOWN and RIGHT), 1 = forced DOWN (sv > sh), 2 = forced RIGHT (sh > sv)
    //   d0, d1 (DOWN children), r0, r1 (RIGHT children)
    //   rew_d = dv & 1, rew_r = dh & 1
    vector<uint32_t> d0(N, UINT32_MAX), d1(N, UINT32_MAX), r0(N, UINT32_MAX), r1(N, UINT32_MAX);
    vector<uint8_t> meta(N, 0); // bit 0: has_down, bit 1: has_right, bit 2: dv0, bit 3: dh0
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < N; i++) {
        auto [x, y, dv, dh] = g.unpack(seen[i]);
        int sv = __builtin_popcount(dv);
        int sh = __builtin_popcount(dh);
        uint8_t m = 0;
        if (sv >= sh) {
            auto [c0, c1] = g.step_down(x, y, dv, dh);
            d0[i] = fm.find(c0);
            d1[i] = fm.find(c1);
            m |= 1u;
            if (dv & 1u) m |= 4u;
        }
        if (sh >= sv) {
            auto [c0, c1] = g.step_right(x, y, dv, dh);
            r0[i] = fm.find(c0);
            r1[i] = fm.find(c1);
            m |= 2u;
            if (dh & 1u) m |= 8u;
        }
        meta[i] = m;
    }
    fprintf(stderr, "Graph built (%.2fs)\n", omp_get_wtime() - t0);

    // 3. Relative Value Iteration (double precision) -> round to exact integer `U` -> integer repair!
    vector<double> V(N, 0.0), Vnext(N, 0.0);
    double r_est = 0.0;
    for (int it = 1; it <= 500; it++) {
        double dmin = 1e100, dmax = -1e100;
        #pragma omp parallel for schedule(static) reduction(min:dmin) reduction(max:dmax)
        for (size_t i = 0; i < N; i++) {
            uint8_t m = meta[i];
            double best = -1e100;
            if (m & 1u) {
                double val = 0.5 * ((double)((m >> 2) & 1u) + V[d0[i]] + V[d1[i]]);
                if (val > best) best = val;
            }
            if (m & 2u) {
                double val = 0.5 * ((double)((m >> 3) & 1u) + V[r0[i]] + V[r1[i]]);
                if (val > best) best = val;
            }
            double diff = best - V[i];
            Vnext[i] = best;
            if (diff < dmin) dmin = diff;
            if (diff > dmax) dmax = diff;
        }
        double shift = 0.5 * (dmin + dmax);
        r_est = shift;
        #pragma omp parallel for schedule(static)
        for (size_t i = 0; i < N; i++) V[i] = Vnext[i] - shift;
        double span = dmax - dmin;
        if (it <= 5 || it % 20 == 0 || span < tol) {
            fprintf(stderr, "  VI it=%3d 2r in [%.9f, %.9f] span=%.2e (%.2fs)\n",
                    it, 2.0 * dmin, 2.0 * dmax, span, omp_get_wtime() - t0);
        }
        if (span < tol) break;
    }

    // 4. Quantize to exact integers `U[i] = round(S * V[i])`, shift so min(U) = 0, then repair!
    double vmin = *min_element(V.begin(), V.end());
    vector<int64_t> U(N);
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < N; i++) {
        U[i] = llround((V[i] - vmin) * (double)S);
    }
    vector<double>().swap(V);
    vector<double>().swap(Vnext);

    // Repair pass to tighten certified integer R up to floor(S * r_est) - 1
    int64_t target_R = (int64_t)floor(r_est * (double)S) - 1;
    for (int step : {1, 2, 4, 8, 16}) {
        int64_t tr = target_R - (step - 1);
        size_t prev_ch = SIZE_MAX;
        bool ok = false;
        for (int k = 0; k < 40; k++) {
            size_t ch = 0;
            for (size_t idx = 0; idx < N; idx++) {
                size_t i = (k & 1) ? (N - 1 - idx) : idx;
                uint8_t m = meta[i];
                int64_t best = INT64_MIN;
                if (m & 1u) {
                    int64_t rew = (m >> 2) & 1u;
                    int64_t bnd = (S * rew + U[d0[i]] + U[d1[i]] - 2 * tr);
                    int64_t u_new = (bnd >= 0) ? (bnd / 2) : ((bnd - 1) / 2);
                    if (u_new > best) best = u_new;
                }
                if (m & 2u) {
                    int64_t rew = (m >> 3) & 1u;
                    int64_t bnd = (S * rew + U[r0[i]] + U[r1[i]] - 2 * tr);
                    int64_t u_new = (bnd >= 0) ? (bnd / 2) : ((bnd - 1) / 2);
                    if (u_new > best) best = u_new;
                }
                if (best < U[i]) { U[i] = best; ch++; }
            }
            if (ch == 0) { ok = true; break; }
            if (k >= 5 && ch >= prev_ch) break;
            prev_ch = ch;
        }
        if (ok) {
            fprintf(stderr, "  repair converged at target R=%lld (%.2fs)\n", (long long)tr, omp_get_wtime() - t0);
            break;
        }
    }

    // Shift so min(U) == 0 (for Nat in Lean!)
    int64_t umin = *min_element(U.begin(), U.end());
    int64_t umax = 0;
    #pragma omp parallel for schedule(static) reduction(max:umax)
    for (size_t i = 0; i < N; i++) {
        U[i] -= umin;
        if (U[i] > umax) umax = U[i];
    }

    // 5. Exact read-only integer certification pass + assign best move (prefer RIGHT=2 for kernel hoisting!)
    int64_t cert_R = INT64_MAX;
    #pragma omp parallel for schedule(static) reduction(min:cert_R)
    for (size_t i = 0; i < N; i++) {
        uint8_t m = meta[i];
        int64_t best_r = INT64_MIN;
        if (m & 1u) {
            int64_t rew = (m >> 2) & 1u;
            int64_t num = S * rew + U[d0[i]] + U[d1[i]] - 2 * U[i];
            int64_t rv = (num >= 0) ? (num / 2) : ((num - 1) / 2);
            if (rv > best_r) best_r = rv;
        }
        if (m & 2u) {
            int64_t rew = (m >> 3) & 1u;
            int64_t num = S * rew + U[r0[i]] + U[r1[i]] - 2 * U[i];
            int64_t rv = (num >= 0) ? (num / 2) : ((num - 1) / 2);
            if (rv > best_r) best_r = rv;
        }
        if (best_r < cert_R) cert_R = best_r;
    }

    // Verify ALL start states present and pick mv (prefer RIGHT=2 over DOWN=1 when both pass cert_R!)
    for (uint32_t x = 0; x < g.P; x++)
        for (uint32_t y = 0; y < g.P; y++)
            if (fm.find(g.canon_key(x, y, 0, 0)) == UINT32_MAX) {
                fprintf(stderr, "FATAL: missing start state!\n");
                return 1;
            }

    vector<uint64_t> Wout(N);
    size_t n_down = 0, n_right = 0;
    #pragma omp parallel for schedule(static) reduction(+:n_down, n_right)
    for (size_t i = 0; i < N; i++) {
        uint8_t m = meta[i];
        bool ok_r = false, ok_d = false;
        if (m & 2u) {
            int64_t rew = (m >> 3) & 1u;
            if (2 * (U[i] + cert_R) <= S * rew + U[r0[i]] + U[r1[i]]) ok_r = true;
        }
        if (m & 1u) {
            int64_t rew = (m >> 2) & 1u;
            if (2 * (U[i] + cert_R) <= S * rew + U[d0[i]] + U[d1[i]]) ok_d = true;
        }
        if (!ok_r && !ok_d) { fprintf(stderr, "FATAL: state %zu failed cert!\n", i); exit(1); }
        uint64_t mv = ok_r ? 2ULL : 1ULL;
        if (mv == 2) n_right++; else n_down++;
        Wout[i] = ((uint64_t)U[i] << 2) | mv;
    }

    // Write binary files
    {
        FILE *f = fopen((prefix + ".states.u64").c_str(), "wb");
        fwrite(seen.data(), sizeof(uint64_t), N, f);
        fclose(f);
        FILE *fw = fopen((prefix + ".W.u64").c_str(), "wb");
        fwrite(Wout.data(), sizeof(uint64_t), N, fw);
        fclose(fw);
    }

    __int128 q = ((__int128)2 * cert_R * 1000000000LL) / S;
    printf("CERTIFIED SingleStepCorner W=%u (w=%u) states=%zu (right=%zu down=%zu) S=2^%u R=%lld K=%lld EXACT 2R/S = %lld.%09lld (%.2fs)\n",
           2 * w, w, N, n_right, n_down, log_s, (long long)cert_R, (long long)umax,
           (long long)(q / 1000000000LL), (long long)(q % 1000000000LL), omp_get_wtime() - t0);
    return 0;
}
