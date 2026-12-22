/*
 * Independent frequency-based degree-sequence sieve and certificate generator.
 * Self-contained C++20; includes no repository headers.
 *
 * Enumerates connected-branch degree multisets of the pair graph P by degree
 * frequencies (1..12) and tests necessary conditions from Propositions 4.2 and
 * 4.4 and Lemma 5.1 for 13 <= k <= n <= through_n at threshold mu = 0.
 *
 * Also checks each surviving bipartite (two-branch) combination against the
 * Opposite-Side Clique Lemma (|X| <= 7: p_Y >= C(t, 2); |X| = 8: p_Y >= C(t, 2) - floor(t/2),
 * where t = max(0, ceil((q_X - |Y|) / 3))).
 *
 * Single-branch (connected P) candidates at k = 13 are reported explicitly and
 * are NOT claimed to be excluded by this sieve alone; they are verified
 * separately by audit/k13_connected.cpp, Route 2 (n <= 44), and scan13.
 *
 * Usage:
 *   degree_audit [--through N] [--json [FILE]]
 */
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using namespace std;

namespace {

int choose2(int n) { return n * (n - 1) / 2; }

int overlap_loss(int q, int active_edges) {
    if (q == 0) return 0;
    if (active_edges <= 0) {
        throw logic_error("positive q requires at least one non-leaf edge");
    }
    const int base = (3 * q) / active_edges;
    const int rem = (3 * q) % active_edges;
    return active_edges * choose2(base) + rem * base;
}

int opposite_clique_min_edges(int x_size, int y_size, int q_x) {
    if (q_x <= y_size) return 0;
    const int t = (q_x - y_size + 2) / 3;
    if (x_size <= 7) return choose2(t);
    if (x_size == 8) return choose2(t) - t / 2;
    return 0;
}

struct BranchItem {
    int s = 0;
    int e = 0;
    int q = 0;
    int w = 0;
    int net = 0;
};

struct Survivor {
    int n = 0;
    int k = 0;
    int p = 0;
    int q = 0;
    int lower_A = 0;
    int b1_s = 0, b1_e = 0, b1_q = 0;
    int b2_s = 0, b2_e = 0, b2_q = 0;
    bool bipartite = false;
    bool excluded_by_bip_lemma = false;
    int required_opposite_edges = 0;
    int actual_opposite_edges = 0;
};

map<tuple<int, int, int>, pair<int, int>> best_branch;
int freq[13] = {};
uint64_t freq_vectors_checked = 0;
uint64_t freq_vectors_accepted = 0;

void evaluate_branch(int m, int s) {
    ++freq_vectors_checked;
    if (s < 2) return;
    int w = 0, h = 0, edges = 0, vertices = 0, stubs = 0;
    for (int j = 12; j >= 1; --j) {
        if (j >= s && freq[j] > 0) return;
        vertices += freq[j];
        stubs += j * freq[j];
        // Necessary degree-sum relaxation: stubs <= v*(v-1) + (2m - stubs).
        if (vertices * (vertices - 1) + 2 * m - stubs < stubs) return;
        w += choose2(j) * freq[j];
        const int min_leaf_nbrs = (j == 1) ? 0 : max(0, j + freq[1] + 1 - s);
        h += freq[j] * min(choose2(j), 12 - 3 * ((min_leaf_nbrs + 2) / 3));
        // Layer-cake bound: 3q <= sum_{j=2}^7 |E(B[S_j])|, where contracting
        // nonempty S_j in connected B yields |E(B[S_j])| <= m - s + |S_j|.
        if (j >= 2 && j <= 7 && vertices > 0) {
            edges += min({choose2(vertices), stubs / 2, m - s + vertices});
        }
    }
    ++freq_vectors_accepted;
    const int nu = m - s + 1;
    int z = 1;
    while (choose2(z + 1) <= nu) ++z;
    const int triangles = nu + z * (z - 1) * (z - 2) / 6 + choose2(nu - choose2(z));
    const int cap = min({edges / 3, h / 3, triangles});
    for (int q = 0; q <= cap; ++q) {
        const int loss = overlap_loss(q, m - freq[1]);
        auto [it, inserted] = best_branch.try_emplace({s, m, q}, w, 2 * w - loss);
        if (!inserted) {
            it->second.first = max(it->second.first, w);
            it->second.second = max(it->second.second, 2 * w - loss);
        }
    }
}

void enumerate_frequencies(int j, int rem, int s, int m) {
    if (s > m + 1) return;
    if (j == 1) {
        if (s + rem > m + 1) return;
        freq[1] = rem;
        evaluate_branch(m, s + rem);
        return;
    }
    for (int count = 0; count * j <= rem; ++count) {
        freq[j] = count;
        enumerate_frequencies(j - 1, rem - count * j, s + count, m);
    }
}

Survivor make_survivor(int n, int lo, const BranchItem& raw_a, const BranchItem& raw_b) {
    BranchItem a = raw_a;
    BranchItem b = raw_b;
    if (b.s > 0 && tie(b.s, b.e, b.q) > tie(a.s, a.e, a.q)) {
        swap(a, b);
    }
    Survivor sv;
    sv.n = n;
    sv.k = a.s + b.s;
    sv.p = a.e + b.e;
    sv.q = a.q + b.q;
    sv.lower_A = lo;
    sv.b1_s = a.s; sv.b1_e = a.e; sv.b1_q = a.q;
    sv.b2_s = b.s; sv.b2_e = b.e; sv.b2_q = b.q;
    sv.bipartite = (b.s > 0);
    if (sv.bipartite) {
        const int req_b2 = opposite_clique_min_edges(a.s, b.s, a.q);
        const int req_b1 = opposite_clique_min_edges(b.s, a.s, b.q);
        if (b.e < req_b2) {
            sv.excluded_by_bip_lemma = true;
            sv.required_opposite_edges = req_b2;
            sv.actual_opposite_edges = b.e;
        } else if (a.e < req_b1) {
            sv.excluded_by_bip_lemma = true;
            sv.required_opposite_edges = req_b1;
            sv.actual_opposite_edges = a.e;
        }
    }
    return sv;
}

string format_survivor_json(const Survivor& s, int indent) {
    string pad(indent, ' ');
    ostringstream os;
    os << pad << "{\n";
    os << pad << "  \"n\": " << s.n << ",\n";
    os << pad << "  \"k\": " << s.k << ",\n";
    os << pad << "  \"p\": " << s.p << ",\n";
    os << pad << "  \"q\": " << s.q << ",\n";
    os << pad << "  \"lower_A\": " << s.lower_A << ",\n";
    os << pad << "  \"bipartite\": " << (s.bipartite ? "true" : "false") << ",\n";
    os << pad << "  \"branch_1\": {\"vertices\": " << s.b1_s
       << ", \"edges\": " << s.b1_e << ", \"triples\": " << s.b1_q << "}";
    if (s.bipartite) {
        os << ",\n" << pad << "  \"branch_2\": {\"vertices\": " << s.b2_s
           << ", \"edges\": " << s.b2_e << ", \"triples\": " << s.b2_q << "},\n";
        os << pad << "  \"excluded_by_opposite_clique_lemma\": "
           << (s.excluded_by_bip_lemma ? "true" : "false") << ",\n";
        os << pad << "  \"required_opposite_edges\": " << s.required_opposite_edges << ",\n";
        os << pad << "  \"actual_opposite_edges\": " << s.actual_opposite_edges << "\n";
    } else {
        os << "\n";
    }
    os << pad << "}";
    return os.str();
}

void write_json_array(ostream& os, const vector<Survivor>& arr) {
    if (arr.empty()) {
        os << "[]";
        return;
    }
    os << "[\n";
    for (size_t i = 0; i < arr.size(); ++i) {
        os << format_survivor_json(arr[i], 4);
        if (i + 1 < arr.size()) os << ",";
        os << "\n";
    }
    os << "  ]";
}

}  // namespace

int main(int argc, char** argv) {
    int through_n = 45;
    bool emit_json = false;
    string json_path;

    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--through") {
            if (i + 1 >= argc) {
                cerr << "Missing argument after --through\n";
                return 2;
            }
            through_n = stoi(argv[++i]);
        } else if (arg == "--json") {
            emit_json = true;
            if (i + 1 < argc && string(argv[i + 1]).rfind("--", 0) != 0) {
                json_path = argv[++i];
            }
        } else {
            cerr << "Usage: degree_audit [--through N] [--json [FILE]]\n";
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

    for (int m = 1; m <= p_max; ++m) {
        enumerate_frequencies(12, 2 * m, 0, m);
    }

    vector<BranchItem> branches;
    branches.reserve(best_branch.size());
    for (const auto& [key, val] : best_branch) {
        const auto [s, e, q] = key;
        branches.push_back({s, e, q, val.first, val.second});
    }

    vector<Survivor> k14_plus, k13_bip, k13_conn;
    uint64_t combined_tested = 0;

    auto test_pair = [&](const BranchItem& a, const BranchItem& b) {
        const int k = a.s + b.s;
        const int p = a.e + b.e;
        const int q = a.q + b.q;
        if (k < 13 || p > p_max || q == 0) return;
        if (b.s > 0 && (min(a.s, b.s) * 4 < k - 1 || a.q > 4 * b.s || b.q > 4 * a.s)) {
            return;
        }
        for (int n = k; n <= through_n; ++n) {
            ++combined_tested;
            const int alpha = max({n - 5, 2 * n - 21, 3 * n - 48});
            const int base = (n - 4) * p + 2 * q;
            const int lo = max((alpha * p + 2) / 3, base - a.w - b.w);
            if (lo + (n - k + 1) / 3 >= choose2(n)) continue;
            if (2 * ((n - 3) * q - base) + a.net + b.net <= 0) continue;
            Survivor sv = make_survivor(n, lo, a, b);
            if (k >= 14) {
                k14_plus.push_back(sv);
            } else if (sv.bipartite) {
                k13_bip.push_back(sv);
            } else {
                k13_conn.push_back(sv);
            }
        }
    };

    for (size_t i = 0; i < branches.size(); ++i) {
        test_pair(branches[i], BranchItem{});
        for (size_t j = 0; j <= i; ++j) {
            test_pair(branches[i], branches[j]);
        }
    }

    auto cmp = [](const Survivor& x, const Survivor& y) {
        return tie(x.k, x.n, x.p, x.q, x.b1_s, x.b1_e, x.b1_q, x.b2_s, x.b2_e, x.b2_q) <
               tie(y.k, y.n, y.p, y.q, y.b1_s, y.b1_e, y.b1_q, y.b2_s, y.b2_e, y.b2_q);
    };
    sort(k14_plus.begin(), k14_plus.end(), cmp);
    sort(k13_bip.begin(), k13_bip.end(), cmp);
    sort(k13_conn.begin(), k13_conn.end(), cmp);

    int k14_remaining = 0;
    for (const auto& s : k14_plus) {
        if (!s.excluded_by_bip_lemma) ++k14_remaining;
    }
    int k13_bip_remaining = 0;
    for (const auto& s : k13_bip) {
        if (!s.excluded_by_bip_lemma) ++k13_bip_remaining;
    }

    bool unexpected = false;
    if (k14_remaining != 0 || k13_bip_remaining != 0) unexpected = true;
    for (const auto& s : k14_plus) {
        if (!(s.n == 45 && s.k == 14 && s.p == 25 && s.q == 25 &&
              s.bipartite && s.b1_s == 7 && s.b2_s == 7 &&
              s.b1_e == 19 && s.b1_q == 25 && s.b2_e == 6 && s.b2_q == 0)) {
            unexpected = true;
        }
    }
    if (through_n == 45 && (k14_plus.size() != 1 || k13_bip.size() != 17 || k13_conn.size() != 13)) {
        unexpected = true;
    }

    ostringstream json_out;
    json_out << "{\n";
    json_out << "  \"through_n\": " << through_n << ",\n";
    json_out << "  \"threshold_mu\": 0,\n";
    json_out << "  \"p_max\": " << p_max << ",\n";
    json_out << "  \"freq_vectors_checked\": " << freq_vectors_checked << ",\n";
    json_out << "  \"freq_vectors_accepted\": " << freq_vectors_accepted << ",\n";
    json_out << "  \"branch_states\": " << branches.size() << ",\n";
    json_out << "  \"combined_states_tested\": " << combined_tested << ",\n";
    json_out << "  \"surviving_combinations_dedup\": "
             << (k14_plus.size() + k13_bip.size() + k13_conn.size()) << ",\n";
    json_out << "  \"k14_plus_candidates\": ";
    write_json_array(json_out, k14_plus);
    json_out << ",\n";
    json_out << "  \"k13_bipartite_candidates\": ";
    write_json_array(json_out, k13_bip);
    json_out << ",\n";
    json_out << "  \"k13_connected_candidates\": ";
    write_json_array(json_out, k13_conn);
    json_out << ",\n";
    json_out << "  \"summary\": {\n";
    json_out << "    \"k14_plus_total\": " << k14_plus.size() << ",\n";
    json_out << "    \"k14_plus_remaining_after_bipartite_lemma\": " << k14_remaining << ",\n";
    json_out << "    \"k13_bipartite_total\": " << k13_bip.size() << ",\n";
    json_out << "    \"k13_bipartite_remaining_after_bipartite_lemma\": " << k13_bip_remaining << ",\n";
    json_out << "    \"k13_connected_total\": " << k13_conn.size() << ",\n";
    json_out << "    \"unexpected_candidates\": " << (unexpected ? "true" : "false") << ",\n";
    json_out << "    \"note\": \"Order-13 single-branch (connected P) survivors are not ruled out by this degree-sequence sieve alone; verify them with audit/k13_connected.cpp, Route 2 (n<=44), or scan13.\"\n";
    json_out << "  }\n";
    json_out << "}\n";

    if (emit_json) {
        if (json_path.empty()) {
            cout << json_out.str();
        } else {
            ofstream f(json_path, ios::binary);
            if (!f) {
                cerr << "Cannot write JSON certificate to " << json_path << "\n";
                return 3;
            }
            f << json_out.str();
            f.close();
            if (!f) {
                cerr << "Incomplete write to " << json_path << "\n";
                return 3;
            }
        }
    }

    if (!emit_json || !json_path.empty()) {
        cout << "through_n=" << through_n
             << " threshold_mu=0"
             << " p_max=" << p_max
             << " branch_states=" << branches.size()
             << " surviving_dedup=" << (k14_plus.size() + k13_bip.size() + k13_conn.size())
             << "\n";
        cout << "k>=14_candidates=" << k14_plus.size()
             << " remaining_after_bipartite_lemma=" << k14_remaining << "\n";
        for (const auto& s : k14_plus) {
            cout << "  k>=14 n=" << s.n << " k=" << s.k << " p=" << s.p << " q=" << s.q
                 << " sides=(" << s.b1_s << "," << s.b2_s << ")"
                 << " split=(" << s.b1_e << "," << s.b1_q << "|" << s.b2_e << "," << s.b2_q << ")"
                 << " lower_A=" << s.lower_A
                 << " bip_lemma=" << (s.excluded_by_bip_lemma ? "excluded" : "UNEXCLUDED")
                 << " (need>=" << s.required_opposite_edges << ", have=" << s.actual_opposite_edges << ")\n";
        }
        cout << "k=13_bipartite_candidates=" << k13_bip.size()
             << " remaining_after_bipartite_lemma=" << k13_bip_remaining << "\n";
        cout << "k=13_connected_candidates=" << k13_conn.size()
             << " (require separate pair-graph realization or scan13)\n";
        if (unexpected) {
            cerr << "ERROR: unexpected surviving candidate(s) detected.\n";
        }
    }

    return unexpected ? 1 : 0;
}
