"""Independent verification of the n = 45 minimal counterexample classification.

This module does NOT import search/classify.py or search/witness.py.
It supports two levels of verification:
1. Full catalog cross-check (--main-dir build --alt-dir audit):
   Compares all 748,584 profiles (k = 2..12) between profiles{k}.txt and
   classes{k}.txt, checks n <= 44 lower-bound gaps, independently extracts the
   unique order-45 core and all 13 low-cost packing components directly from
   classes{k}.txt, generates all 112 expected isomorphism classes, and checks
   exact component-by-component graph isomorphism and zero forcing coefficients
   on build/minimal45.json.
2. Standalone certificate check (default when classes10..12.txt are absent):
   Independently constructs the (1,1,3)-tree core D and the 13 packing graphs,
   generates all 112 expected classes via state expansion and the 1D excess
   generating function, validates all 36 core isomorphism certificates, and
   verifies every entry of minimal45.json (schema, edges, exact graph
   isomorphism, loss, margin, filling, and direct backward zero forcing).

All critical checks raise explicit exceptions (never bare assert) so checks
remain active under `python -O`.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pairs(n):
    return n * (n - 1) // 2


def parse_profile_rows(path):
    rows = []
    with Path(path).open(encoding="ascii") as stream:
        for lineno, raw in enumerate(stream, 1):
            parts = raw.split()
            require(len(parts) == 9, f"Malformed row at {path}:{lineno}")
            profile = tuple(int(x) for x in parts[:7])
            mult = int(parts[7])
            bits = parts[8]
            k = profile[0]
            require(len(bits) == pairs(k) and set(bits) <= {"0", "1"}, f"Invalid bitstring at {path}:{lineno}")
            require(mult > 0, f"Non-positive multiplicity at {path}:{lineno}")
            rows.append((profile, mult, bits))
    return rows


def adj_from_bits(k, bits):
    require(isinstance(bits, str) and len(bits) == pairs(k) and set(bits) <= {"0", "1"}, "Invalid graph bitstring")
    adj = [set() for _ in range(k)]
    for (u, v), ch in zip(combinations(range(k), 2), bits):
        if ch == "1":
            adj[u].add(v)
            adj[v].add(u)
    return adj


def adj_from_edges(n, edges):
    require(isinstance(edges, list), "H_edges must be a list")
    adj = [set() for _ in range(n)]
    seen = set()
    for edge in edges:
        require(isinstance(edge, (list, tuple)) and len(edge) == 2, f"Invalid edge entry: {edge!r}")
        u, v = edge
        require(isinstance(u, int) and not isinstance(u, bool) and isinstance(v, int) and not isinstance(v, bool),
                f"Non-integer edge endpoint: {edge!r}")
        require(0 <= u < n and 0 <= v < n, f"Vertex out of range [0, {n}): {edge!r}")
        require(u != v, f"Self-loop detected: {edge!r}")
        key = (u, v) if u < v else (v, u)
        require(key not in seen, f"Duplicate edge detected: {edge!r}")
        seen.add(key)
        adj[u].add(v)
        adj[v].add(u)
    return adj


def connected_component_adjs(adj):
    n = len(adj)
    visited = [False] * n
    comps = []
    for start in range(n):
        if visited[start]:
            continue
        order = [start]
        visited[start] = True
        for u in order:
            for w in sorted(adj[u]):
                if not visited[w]:
                    visited[w] = True
                    order.append(w)
        idx = {v: i for i, v in enumerate(order)}
        sub = [{idx[w] for w in adj[v]} for v in order]
        comps.append(sub)
    return comps


def verify_permutation(adj_a, adj_b, perm):
    k = len(adj_a)
    if len(adj_b) != k or not isinstance(perm, (list, tuple)) or len(perm) != k:
        return False
    if any(not isinstance(x, int) or isinstance(x, bool) for x in perm):
        return False
    if sorted(perm) != list(range(k)):
        return False
    for u in range(k):
        pu = perm[u]
        for v in range(u + 1, k):
            if (v in adj_a[u]) != (perm[v] in adj_b[pu]):
                return False
    return True


def find_isomorphism(adj_a, adj_b):
    """Exact graph isomorphism solver returning a verified permutation list or None."""
    k = len(adj_a)
    if len(adj_b) != k:
        return None
    if sum(len(x) for x in adj_a) != sum(len(x) for x in adj_b):
        return None
    sig_a = [(len(adj_a[i]), tuple(sorted(len(adj_a[u]) for u in adj_a[i]))) for i in range(k)]
    sig_b = [(len(adj_b[i]), tuple(sorted(len(adj_b[u]) for u in adj_b[i]))) for i in range(k)]
    if sorted(sig_a) != sorted(sig_b):
        return None

    candidates = [[j for j in range(k) if sig_a[i] == sig_b[j]] for i in range(k)]
    if any(not c for c in candidates):
        return None

    mapping = {}
    used = [False] * k

    def backtrack():
        if len(mapping) == k:
            return True
        # Pick unmapped vertex with most already-mapped neighbors, breaking ties by fewest candidates.
        i = max(
            (v for v in range(k) if v not in mapping),
            key=lambda v: (sum(1 for u in adj_a[v] if u in mapping), -len(candidates[v])),
        )
        for j in candidates[i]:
            if used[j]:
                continue
            if all((u in adj_a[i]) == (w in adj_b[j]) for u, w in mapping.items()):
                mapping[i] = j
                used[j] = True
                if backtrack():
                    return True
                del mapping[i]
                used[j] = False
        return False

    if not backtrack():
        return None
    perm = [mapping[i] for i in range(k)]
    require(verify_permutation(adj_a, adj_b, perm), "Internal error: unverified isomorphism")
    return perm


def build_core11_adj():
    """Construct the 11-vertex bipartite core D directly from the (1,1,3) tree."""
    x_verts = [0, 5, 6, 7, 8, 9]
    tree_edges = [(8, 9), (6, 7), (5, 9), (7, 8), (0, 9)]
    y_verts = [1, 2, 3, 4, 10]
    edges = []
    for y, te in zip(y_verts, tree_edges):
        for x in x_verts:
            if x not in te:
                edges.append((min(x, y), max(x, y)))
    return adj_from_edges(11, edges)


def build_packing_library():
    """Return canonical metadata and adjacency lists for the 13 nontrivial packing types."""
    lib = {}
    for s in range(2, 6):
        edges = list(combinations(range(s), 2))
        lib[f"K{s}"] = (s, pairs(s), adj_from_edges(s, edges))
    for a in range(1, 5):
        for b in range(a, 5):
            if (a, b) == (1, 1):
                continue
            edges = [(x, a + y) for x in range(a) for y in range(b)]
            lib[f"K{a},{b}"] = (a + b, pairs(a) + pairs(b), adj_from_edges(a + b, edges))
    require(len(lib) == 13, f"Expected 13 packing types, got {len(lib)}")
    return lib


def enumerate_expected_fillings(budget=15, remaining_vertices=34):
    """Independently enumerate all valid packings by state expansion + 1D excess GF."""
    lib = build_packing_library()
    items = [(name, order, loss) for name, (order, loss, _) in sorted(lib.items())]

    states = [{} for _ in range(remaining_vertices + 1)]
    for r in range(remaining_vertices + 1):
        loss_r = pairs(r)
        if loss_r <= budget:
            key = (("K1", r),) if r > 0 else ()
            states[r][key] = loss_r

    for v in range(remaining_vertices + 1):
        for multiset_key, cur_loss in list(states[v].items()):
            counts = dict(multiset_key)
            for name, order, loss in items:
                nv = v + order
                nl = cur_loss + loss
                if nv <= remaining_vertices and nl <= budget:
                    new_counts = dict(counts)
                    new_counts[name] = new_counts.get(name, 0) + 1
                    new_key = tuple(sorted(new_counts.items()))
                    if new_key in states[nv]:
                        require(states[nv][new_key] == nl, f"Inconsistent loss for {new_key}")
                    else:
                        states[nv][new_key] = nl

    expected = {key: (16 - loss, loss) for key, loss in states[remaining_vertices].items()}

    # Cross-check with the 1D excess generating function delta(F) = 3*loss(F) - |V(F)|.
    # For budget = 15, remaining = 34: 3*L - 34 <= 11; only delta in {1, 2, 5, 6, 7, 12}
    # and r in {0, 1, 2, 3} (delta = 0, -1, 1, 6) can appear.
    b_coeff = [0] * 13
    b_coeff[0] = 1
    for delta in (1, 2, 5, 6, 7, 12):
        for t in range(delta, 13):
            b_coeff[t] += b_coeff[t - delta]
    gf_by_depth = {}
    for loss in range(11, 16):
        excess = 3 * loss - remaining_vertices
        cnt = 0
        for dr in (-1, 0, 1, 6):
            if 0 <= excess - dr <= 12:
                cnt += b_coeff[excess - dr]
        gf_by_depth[16 - loss] = cnt

    state_by_depth = dict(sorted(Counter(margin for margin, _ in expected.values()).items()))
    require(state_by_depth == gf_by_depth == {1: 61, 2: 32, 3: 13, 4: 5, 5: 1},
            f"Depth distribution mismatch: states={state_by_depth}, gf={gf_by_depth}")
    return expected


def compute_c0_to_5_independent(n, adj):
    """Independent backward zero forcing count on the full n-vertex graph H = comp(G).

    For n >= 8 and Delta(H) <= 4, G has no isolated vertices. We compute c_0..c_5
    directly from the forcing rule on H without using component decomposition.
    """
    require(n >= 8, "Direct counter requires n >= 8")
    max_deg = max((len(x) for x in adj), default=0)
    require(max_deg <= 4, f"Delta(H) = {max_deg} > 4")

    # Layer 0 and 1: every singleton succeeds since deg_G(v) >= n - 5 >= 3.
    c0 = 1
    c1 = n

    # Layer 2: unordered pairs {u, v} succeed iff u and v are not twins in H.
    good_pairs = set()
    for u in range(n):
        nu = adj[u]
        for v in range(u + 1, n):
            if (nu - {v}) != (adj[v] - {u}):
                good_pairs.add((u, v))
    c2 = len(good_pairs)

    # Layer 3: U union {x} where U is a successful pair inside N_H(c) and x not in N_H[c].
    good_triples = set()
    nbhd_pairs = set()
    for c in range(n):
        nbrs = sorted(adj[c])
        closed = adj[c] | {c}
        outside = [x for x in range(n) if x not in closed]
        for u, v in combinations(nbrs, 2):
            if (u, v) in good_pairs:
                nbhd_pairs.add((u, v))
                for x in outside:
                    t = (x, u, v) if x < u else ((u, x, v) if x < v else (u, v, x))
                    good_triples.add(t)
    c3 = len(good_triples)

    # Layer 4: T union {x} where T is a successful triple inside N_H(c) and x not in N_H[c].
    good_quads = set()
    for c in range(n):
        nbrs = sorted(adj[c])
        if len(nbrs) < 3:
            continue
        closed = adj[c] | {c}
        outside = [x for x in range(n) if x not in closed]
        for t in combinations(nbrs, 3):
            if t in good_triples:
                u, v, w = t
                for x in outside:
                    q = tuple(sorted((u, v, w, x)))
                    good_quads.add(q)
    c4 = len(good_quads)

    # Layer 5: Q union {x} where Q = N_H(c) (size 4) is a successful 4-set and x not in N_H[c].
    good_quints = set()
    for c in range(n):
        nbrs = sorted(adj[c])
        if len(nbrs) != 4:
            continue
        q = tuple(nbrs)
        if q in good_quads:
            closed = adj[c] | {c}
            for x in range(n):
                if x not in closed:
                    good_quints.add(tuple(sorted((*q, x))))
    c5 = len(good_quints)
    return [c0, c1, c2, c3, c4, c5]


def verify_catalogs(main_dir, alt_dir):
    """Cross-check profiles2..12.txt against classes2..12.txt and extract core + cheap types."""
    main_dir = Path(main_dir)
    alt_dir = Path(alt_dir)
    core_canon = build_core11_adj()
    packing_lib = build_packing_library()

    total_profiles = 0
    total_connected = 0
    min_gaps = {}
    cores = []
    cheap_extracted = []

    for k in range(2, 13):
        src_rows = parse_profile_rows(main_dir / f"profiles{k}.txt")
        alt_rows = parse_profile_rows(alt_dir / f"classes{k}.txt")
        src_set = {prof for prof, _, _ in src_rows}
        require(len(src_set) == len(src_rows), f"Duplicate profile in profiles{k}.txt")

        order_classes = 0
        for prof, mult, bits in alt_rows:
            require(prof in src_set, f"Profile in classes{k}.txt missing from profiles{k}.txt: {prof}")
            src_set.remove(prof)
            order_classes += mult
            total_profiles += 1

            size, delta, twin, a3, a4, p, q = prof
            require(size == k, f"Order mismatch in classes{k}.txt: {prof}")
            A45 = a3 + (45 - k) * p
            if A45 + twin <= 15:
                require(mult == 1 and a4 + q == 0, f"Unexpected low-cost component: {prof}, mult={mult}")
                cheap_extracted.append((k, A45 + twin, adj_from_bits(k, bits), prof))

            if a3 >= a4 and p >= q:
                continue
            for n in range(max(k, 8), 46):
                A = a3 + (n - k) * p
                B = a4 + (n - k) * q
                if B <= A:
                    continue
                if n < 45:
                    gap = A - pairs(n)
                    require(gap >= 0, f"Counterexample candidate below 45: {prof} at n={n}")
                    min_gaps[k] = min(min_gaps.get(k, 10**9), gap)
                elif A + twin + (46 - k) // 3 < 990:
                    cores.append((prof, mult, adj_from_bits(k, bits)))

        require(not src_set, f"Profiles in profiles{k}.txt missing from classes{k}.txt: {len(src_set)}")
        total_connected += order_classes

    require(total_profiles == 748584, f"Expected 748584 profiles, got {total_profiles}")
    require(total_connected == 7643971, f"Expected 7643971 connected graphs, got {total_connected}")
    require(min_gaps == {8: 67, 9: 45, 10: 59, 11: 4, 12: 115}, f"Unexpected min gaps: {min_gaps}")
    require(len(cores) == 1 and cores[0][1] == 1, f"Expected unique core class, got {cores}")

    core_prof, _, core_adj = cores[0]
    require(core_prof == (11, 4, 0, 158, 139, 24, 25), f"Unexpected core profile: {core_prof}")
    require(find_isomorphism(core_adj, core_canon) is not None, "Extracted core is not isomorphic to D")

    require(len(cheap_extracted) == 13, f"Expected 13 cheap component types, got {len(cheap_extracted)}")
    matched_names = set()
    for k, loss, adj, prof in cheap_extracted:
        matches = [
            name for name, (order, closs, cadj) in packing_lib.items()
            if order == k and closs == loss and find_isomorphism(adj, cadj) is not None
        ]
        require(len(matches) == 1, f"Cheap component {prof} matched {matches}")
        matched_names.add(matches[0])
    require(matched_names == set(packing_lib.keys()), "Extracted cheap types do not match the 13 packing types")

    return {
        "total_profiles": total_profiles,
        "total_connected": total_connected,
        "min_gaps": min_gaps,
        "core_profile": core_prof,
        "cheap_types": len(cheap_extracted),
    }


def identify_component(comp_adj, core_adj, packing_lib):
    order = len(comp_adj)
    if order == 1:
        return "K1"
    if order == 11 and find_isomorphism(comp_adj, core_adj) is not None:
        return "CORE11"
    matches = [
        name for name, (porder, _, padj) in packing_lib.items()
        if porder == order and find_isomorphism(comp_adj, padj) is not None
    ]
    require(len(matches) == 1, f"Component of order {order} matched {matches}")
    return matches[0]


def verify_minimal45_json(json_path, cores_path=None, check_zf=True):
    """Strictly validate minimal45.json against independent classification & exact isomorphism."""
    json_path = Path(json_path)
    raw = json_path.read_text(encoding="ascii")
    require(raw.strip() != "", f"Empty JSON file: {json_path}")
    try:
        payload = json.loads(raw)
    except json.JSONDecodeError as exc:
        raise ValueError(f"Malformed/truncated JSON in {json_path}: {exc}") from exc

    require(isinstance(payload, dict), "Top-level JSON must be an object")
    for key in ("core11", "core_maps", "classes"):
        require(key in payload, f"Missing required top-level key: {key}")

    core_canon = build_core11_adj()
    packing_lib = build_packing_library()
    expected = enumerate_expected_fillings()

    # Validate core11 and all 36 core isomorphism certificates.
    core11_adj = adj_from_bits(11, payload["core11"])
    require(find_isomorphism(core11_adj, core_canon) is not None, "core11 is not isomorphic to D")

    core_maps = payload["core_maps"]
    require(isinstance(core_maps, list) and len(core_maps) == 36, f"Expected 36 core_maps, got {len(core_maps) if isinstance(core_maps, list) else type(core_maps)}")
    if cores_path is not None:
        core_lines = Path(cores_path).read_text(encoding="ascii").splitlines()
        require(len(core_lines) == 36, f"Expected 36 lines in {cores_path}, got {len(core_lines)}")
        require([m.get("bits") for m in core_maps] == core_lines, "core_maps bits disagree with cores11.txt")

    for idx, item in enumerate(core_maps):
        require(isinstance(item, dict) and "bits" in item and "to_core11" in item, f"Malformed core_maps[{idx}]")
        src_adj = adj_from_bits(11, item["bits"])
        require(verify_permutation(src_adj, core11_adj, item["to_core11"]),
                f"Invalid core isomorphism certificate at core_maps[{idx}]")

    # Validate all 112 minimal counterexample classes.
    classes = payload["classes"]
    require(isinstance(classes, list) and len(classes) > 0, "classes must be a non-empty list")

    seen = {}
    duplicates = 0
    for idx, entry in enumerate(classes):
        require(isinstance(entry, dict), f"classes[{idx}] must be an object")
        for field in ("loss", "margin", "filling", "c0_to_5", "H_edges"):
            require(field in entry, f"Missing field '{field}' in classes[{idx}]")

        loss = entry["loss"]
        margin = entry["margin"]
        filling = entry["filling"]
        c0_to_5 = entry["c0_to_5"]
        edges = entry["H_edges"]

        require(isinstance(loss, int) and not isinstance(loss, bool), f"Invalid loss in classes[{idx}]")
        require(isinstance(margin, int) and not isinstance(margin, bool), f"Invalid margin in classes[{idx}]")
        require(isinstance(filling, dict), f"Invalid filling in classes[{idx}]")
        require(isinstance(c0_to_5, list) and len(c0_to_5) == 6, f"Invalid c0_to_5 in classes[{idx}]")

        adj = adj_from_edges(45, edges)
        require(max(len(x) for x in adj) == 4, f"Delta(H) != 4 in classes[{idx}]")

        comps = connected_component_adjs(adj)
        counts = Counter(identify_component(c, core_canon, packing_lib) for c in comps)
        require(counts.pop("CORE11", 0) == 1, f"Class {idx} does not contain exactly one copy of core D")

        actual_filling = dict(sorted(counts.items()))
        require(actual_filling == filling, f"Filling label mismatch in classes[{idx}]: {actual_filling} vs {filling}")

        # Verify order, edge count, loss, margin, and polynomial coefficients independently.
        r = counts.get("K1", 0)
        ext_vertices = r + sum(packing_lib[name][0] * mult for name, mult in counts.items() if name != "K1")
        require(ext_vertices == 34, f"Exterior vertex count != 34 in classes[{idx}]: {ext_vertices}")

        expected_edges = 20 + sum((sum(len(x) for x in packing_lib[name][2]) // 2) * mult
                                  for name, mult in counts.items() if name != "K1")
        require(len(edges) == expected_edges, f"Edge count mismatch in classes[{idx}]: {len(edges)} vs {expected_edges}")

        actual_loss = pairs(r) + sum(packing_lib[name][1] * mult for name, mult in counts.items() if name != "K1")
        require(loss == actual_loss, f"Loss mismatch in classes[{idx}]: {loss} vs {actual_loss}")
        require(11 <= loss <= 15, f"Loss out of range [11, 15] in classes[{idx}]: {loss}")
        require(margin == 16 - loss, f"Margin mismatch in classes[{idx}]: {margin} vs {16 - loss}")
        expected_c = [1, 45, 990 - loss, 974, 989, 314]
        require(c0_to_5 == expected_c, f"c0_to_5 mismatch in classes[{idx}]: {c0_to_5} vs {expected_c}")

        if check_zf:
            computed_c = compute_c0_to_5_independent(45, adj)
            require(computed_c == c0_to_5, f"Zero forcing count mismatch in classes[{idx}]: {computed_c} vs {c0_to_5}")

        sig = tuple(sorted(counts.items()))
        if sig in seen:
            duplicates += 1
        else:
            seen[sig] = (margin, loss)

    missing = set(expected.keys()) - set(seen.keys())
    extra = set(seen.keys()) - set(expected.keys())
    depth_mismatch = [sig for sig in seen.keys() & expected.keys() if seen[sig] != expected[sig]]

    require(
        duplicates == 0 and not missing and not extra and not depth_mismatch,
        f"Classification mismatch: expected={len(expected)}, entries={len(classes)}, "
        f"duplicates={duplicates}, missing={len(missing)}, extra={len(extra)}, "
        f"depth_mismatch={len(depth_mismatch)}",
    )

    depths = dict(sorted(Counter(m for m, _ in seen.values()).items()))
    return {
        "expected": len(expected),
        "entries": len(classes),
        "duplicates": duplicates,
        "missing": len(missing),
        "extra": len(extra),
        "depths": depths,
    }


def main(argv=None):
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description="Independent classification and isomorphism verifier for n = 45.")
    parser.add_argument("--json", type=Path, default=root / "build" / "minimal45.json")
    parser.add_argument("--cores", type=Path, default=root / "build" / "cores11.txt")
    parser.add_argument("--main-dir", type=Path, default=None, help="Directory containing profiles2..12.txt")
    parser.add_argument("--alt-dir", type=Path, default=None, help="Directory containing classes2..12.txt")
    parser.add_argument("--skip-zf", action="store_true", help="Skip direct backward zero forcing check")
    args = parser.parse_args(argv)

    if args.main_dir is not None or args.alt_dir is not None:
        require(args.main_dir is not None and args.alt_dir is not None,
                "Pass both --main-dir and --alt-dir for full catalog cross-checking")
        cat = verify_catalogs(args.main_dir, args.alt_dir)
        print(
            f"Catalogs verified: profiles={cat['total_profiles']} "
            f"connected_classes={cat['total_connected']} "
            f"cheap_types={cat['cheap_types']} core={cat['core_profile']}"
        )

    cores_path = args.cores if args.cores and args.cores.is_file() else None
    res = verify_minimal45_json(args.json, cores_path=cores_path, check_zf=not args.skip_zf)
    print(
        f"Classification verified ({args.json.name}): expected={res['expected']} "
        f"duplicates={res['duplicates']} missing={res['missing']} extra={res['extra']} "
        f"depths={res['depths']}"
    )


if __name__ == "__main__":
    main()
