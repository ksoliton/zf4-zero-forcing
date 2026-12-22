/*
 * Independent connected pair-graph verifier for order k = 13 and 13 <= n <= 45 (mu = 0).
 * Self-contained C++20; includes no repository headers.
 *
 * Complements audit/degree_audit.cpp (which leaves 13 single-branch connected-P
 * combinations at k = 13 after the Opposite-Side Clique Lemma excludes all
 * bipartite k >= 13 candidates for n <= 45).
 *
 * Enumerates all non-increasing degree sequences of connected 13-vertex pair
 * graphs P (12 <= p <= 34, 1 <= d_i <= 12) passing necessary bounds from
 * Propositions 4.2 and 4.4 and Lemma 5.1, realizes every matching simple graph
 * P with at least q_0 triangles via maximum-residual-degree branching, and checks
 * connectivity, per-vertex triangle capacities, and the triangle-support 4-set
 * upper bound B_C <= Y + (n - |S|)q for every 13 <= n <= 45 at mu = 0.
 */
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using namespace std;

namespace {

using Mask = unsigned;
constexpr int K = 13;
constexpr int MAX_P = 34;

inline int pc(Mask x) { return popcount(x); }
inline int first(Mask x) { return countr_zero(x); }
inline Mask bit(int i) { return Mask(1) << i; }
inline Mask low(Mask x) { return x & (Mask(0) - x); }
inline int choose2(int x) { return x * (x - 1) / 2; }

inline int kruskal_katona_tri(int m) {
    int z = 1;
    while (choose2(z + 1) <= m) ++z;
    return z * (z - 1) * (z - 2) / 6 + choose2(m - choose2(z));
}

inline int overlap_loss(int q, int active_edges) {
    if (q == 0) return 0;
    if (active_edges <= 0) {
        throw logic_error("positive q requires at least one non-leaf edge");
    }
    const int base = (3 * q) / active_edges;
    const int rem = (3 * q) % active_edges;
    return active_edges * choose2(base) + rem * base;
}

int through_n = 45;
int p_cur = 0;
int q0 = 0;
int d[K] = {};
int W_cur = 0;
Mask h[K] = {};

uint64_t seqs_tested = 0;
uint64_t seqs_realized = 0;
uint64_t search_nodes = 0;
uint64_t graphs_checked = 0;
uint64_t eligible_graphs = 0;
uint64_t survivors = 0;

bool feasible_for_some_n(int q, int tri_lb, int loss, int quad_ub, int supp_size) {
    for (int n = K; n <= through_n; ++n) {
        const int alpha = max({n - 5, 2 * n - 21, 3 * (n - 16)});
        const int A_lb = max((alpha * p_cur + 2) / 3, (n - 4) * p_cur - W_cur + tri_lb + q);
        if (A_lb + (n - K + 1) / 3 >= choose2(n)) continue;
        int B_ub = (n - 3) * q - (loss + 1) / 2;
        if (quad_ub >= 0) {
            B_ub = min(B_ub, quad_ub + (n - supp_size) * q);
        }
        if (B_ub > A_lb) return true;
    }
    return false;
}

void test_realized_graph(int t) {
    if (t < q0) return;
    ++graphs_checked;

    // Verify P is connected (single branch).
    Mask reached = 1, todo = 1;
    while (todo) {
        const Mask fresh = h[first(todo)] & ~reached;
        todo = (todo & (todo - 1)) | fresh;
        reached |= fresh;
    }
    if (pc(reached) != K) return;

    // Exact per-vertex Q-capacity from actual triangles and non-triangle edges.
    int cap = 0;
    int tri_edge_double = 0;
    Mask support = 0;
    for (int i = 0; i < K; ++i) {
        int links = 0;
        int loose = 0;
        for (Mask b = h[i]; b; b &= b - 1) {
            const int common = pc(h[i] & h[first(b)]);
            links += min(common, 6);
            if (common == 0) ++loose;
            else ++tri_edge_double;
        }
        if (links > 0) support |= bit(i);
        cap += min(links / 2, 12 - 3 * ((loose + 2) / 3));
    }
    if (cap < 3 * q0) return;
    ++eligible_graphs;

    // Exact count Y of 4-subsets of S = support(triangles(P)) containing a triangle.
    static uint64_t tags[1 << K];
    int quads = 0;
    for (int i = 0; i < K; ++i) {
        for (Mask x = h[i] & (bit(i) - 1); x; x &= x - 1) {
            const int j = first(x);
            for (Mask z = h[i] & h[j] & (bit(j) - 1); z; z &= z - 1) {
                const Mask tr = bit(i) | bit(j) | low(z);
                for (Mask v = support ^ tr; v; v &= v - 1) {
                    uint64_t& stamp = tags[tr | low(v)];
                    if (stamp != eligible_graphs) {
                        stamp = eligible_graphs;
                        ++quads;
                    }
                }
            }
        }
    }

    const int supp_size = pc(support);
    const int tri_edges = tri_edge_double / 2;
    for (int q = q0; q <= min(t, cap / 3); ++q) {
        if (feasible_for_some_n(q, t, overlap_loss(q, tri_edges), quads, supp_size)) {
            ++survivors;
            cout << "SURVIVOR k=" << K << " p=" << p_cur << " q=" << q << " t=" << t << "\n";
            return;
        }
    }
}

void realize_step(Mask active, int tri);

void choose_neighbors(Mask active, int v, Mask rest, int need, Mask take, int tri) {
    if (need == 0) {
        for (Mask b = take; b; b &= b - 1) {
            const int u = first(b);
            tri += pc(h[u] & h[v]);
            h[u] |= bit(v);
        }
        h[v] |= take;
        realize_step(active ^ bit(v), tri);
        h[v] ^= take;
        for (Mask b = take; b; b &= b - 1) {
            h[first(b)] ^= bit(v);
        }
        return;
    }
    if (need > pc(rest)) return;
    const int j = first(rest);
    Mask cell = 0;
    for (Mask b = rest; b; b &= b - 1) {
        const int u = first(b);
        if (d[u] == d[j] && h[u] == h[j]) cell |= low(b);
    }
    rest ^= cell;
    choose_neighbors(active, v, rest, need, take, tri);
    while (need > 0 && cell != 0) {
        take |= low(cell);
        cell &= cell - 1;
        choose_neighbors(active, v, rest, --need, take, tri);
    }
}

void realize_step(Mask active, int tri) {
    ++search_nodes;
    int max_rem = 0;
    int v = -1;
    int rem[K] = {};
    int wedge_rem = 0;
    int sum_rem = 0;
    Mask unsat = 0;
    for (Mask b = active; b; b &= b - 1) {
        const int j = first(b);
        const int r = d[j] - pc(h[j]);
        rem[j] = r;
        if (r > max_rem) {
            max_rem = r;
            v = j;
        }
        if (r > 0) unsat |= bit(j);
        sum_rem += r;
        wedge_rem += choose2(r);
    }
    if (max_rem == 0) {
        test_realized_graph(tri);
        return;
    }
    if (max_rem >= pc(unsat)) return;

    // Upper bound on triangles still to be formed:
    // (1) all 3 vertices in unsat <= min(wedge_rem/3, K(sum_rem/2));
    // (2) 1 settled + 2 unsat <= extra/2 by picking top rem[i] settled common-neighbor counts.
    const int ub_inner = tri + min(wedge_rem / 3, kruskal_katona_tri(sum_rem / 2));
    if (ub_inner < q0) {
        int extra = 0;
        for (Mask b = unsat; b; b &= b - 1) {
            const int i = first(b);
            int buckets[K] = {};
            for (Mask g = unsat ^ bit(i); g; g &= g - 1) {
                ++buckets[pc(h[i] & h[first(g)])];
            }
            int need = rem[i];
            for (int c = pc(h[i]); c > 0 && need > 0; --c) {
                const int take = min(buckets[c], need);
                extra += c * take;
                need -= take;
            }
        }
        if (ub_inner + extra / 2 < q0) return;
    }
    choose_neighbors(active, v, unsat ^ bit(v), max_rem, 0, tri);
}

void evaluate_sequence() {
    ++seqs_tested;
    const int leaves = int(count(d, d + K, 1));
    int vertex_cap = 0;
    int prefix = 0;
    int edge_cap = 0;
    W_cur = 0;

    for (int i = 0; i < K; ++i) {
        const int a = d[i];
        prefix += a;
        int rhs = i * (i + 1);
        for (int j = i + 1; j < K; ++j) rhs += min(i + 1, d[j]);
        if (prefix > rhs) return;

        int link = 0;
        for (int j = 0; j < a + (i < a ? 1 : 0); ++j) {
            if (j != i) link += min({6, a - 1, d[j] - 1});
        }
        const int min_leaf_nbrs = (a >= 2) ? max(0, a + 1 - K + leaves) : 0;
        vertex_cap += min({choose2(a), link / 2, 12 - 3 * ((min_leaf_nbrs + 2) / 3)});
        W_cur += choose2(a);
    }

    for (int j = 2; j <= 7; ++j) {
        int v_j = 0;
        int h_j = 0;
        while (v_j < K && d[v_j] >= j) h_j += d[v_j++];
        if (v_j > 0) {
            edge_cap += min({choose2(v_j), h_j / 2, p_cur - K + v_j});
        }
    }

    const int nu = p_cur - K + 1;
    const int q_upper = min({vertex_cap / 3, edge_cap / 3, nu + kruskal_katona_tri(nu)});
    for (int q = 1; q <= q_upper; ++q) {
        if (feasible_for_some_n(q, q, overlap_loss(q, p_cur - leaves), -1, 0)) {
            q0 = q;
            ++seqs_realized;
            realize_step(bit(K) - 1, 0);
            break;
        }
    }
}

void generate_sequences(int idx, int rem_sum, int cap) {
    if (idx == K) {
        if (rem_sum == 0) evaluate_sequence();
        return;
    }
    const int hi = min(cap, rem_sum - (K - idx - 1));
    for (int a = hi; a * (K - idx) >= rem_sum; --a) {
        d[idx] = a;
        generate_sequences(idx + 1, rem_sum - a, a);
    }
}

}  // namespace

int main(int argc, char** argv) {
    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--through" && i + 1 < argc) {
            through_n = stoi(argv[++i]);
        } else {
            cerr << "Usage: k13_connected [--through N]\n";
            return 2;
        }
    }
    if (through_n < 13 || through_n > 45) {
        cerr << "Supported --through range is 13..45 (mu = 0).\n";
        return 2;
    }

    int p_max = 0;
    for (int n = 13; n <= through_n; ++n) {
        const int alpha = max({n - 5, 2 * n - 21, 3 * n - 48});
        p_max = max(p_max, (3 * choose2(n) - 1) / alpha);
    }
    if (p_max > MAX_P) return 3;

    for (p_cur = K - 1; p_cur <= p_max; ++p_cur) {
        const uint64_t s0 = seqs_realized;
        const uint64_t g0 = graphs_checked;
        const uint64_t e0 = eligible_graphs;
        generate_sequences(0, 2 * p_cur, K - 1);
        if (seqs_realized > s0) {
            cout << "p=" << p_cur
                 << " sequences=" << (seqs_realized - s0)
                 << " graphs=" << (graphs_checked - g0)
                 << " eligible=" << (eligible_graphs - e0)
                 << " survivors=" << survivors << "\n";
        }
    }

    cout << "k=13 through_n=" << through_n
         << " threshold_mu=0"
         << " sequences_tested=" << seqs_tested
         << " sequences_realized=" << seqs_realized
         << " nodes=" << search_nodes
         << " graphs=" << graphs_checked
         << " eligible=" << eligible_graphs
         << " survivors=" << survivors << "\n";

    if (survivors != 0 || seqs_tested == 0) {
        cerr << "ERROR: verification failed (survivors=" << survivors << ")\n";
        return 1;
    }
    return 0;
}
