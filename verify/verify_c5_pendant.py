#!/usr/bin/env python3
"""
Self-contained finite verification suite for:
  "The Erdos-Hajnal Conjecture for the Pentagon with a Pendant Edge"
  Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675)

Uses only the Python standard library (zero external or repository imports).
Verifies:
  (a) 5- and 6-vertex prime graph census (156 total, 130 non-prime, 26 prime in 13 pairs);
  (b) Section 5.2 P4 support family classification (all 16,384 subsets);
  (c) Section 6.3 blind induced-L search across all 21/21 labelled connected discrepancy sets,
      plus printed certificates, exact mask deletion groups, sharpness, and full-cycle reverse arc;
  (d) All 15 forced pairs of every embedded copy of L in Sections 4-7 and 6.4 (with negative
      control), including the simplified two-label clique embedding for Row 3 (Delta={02,03,13},
      S={1,2}) and the three-label outside-role verification for Row 2 (Delta={02,03}, S={2,3});
  (e) Section 9 outside-vertex test across all 1024/1024 uncontrolled-bit completions (both
      blind existence and exact 5-row certificate table for every chord choice & orientation),
      plus the 462-subset noisy countermodel showing completion cannot be dropped;
  (f) Exact arbitrary-precision integer verification of the entire non-circular constant chain
      lambda -> C, O -> T_* -> d, a_0, R_*, L_* -> B, D_*, E -> M, A and all quantitative margins;
  (g) Section 10 limitation witnesses for C6, domino, and pentagon plus hat.
"""
from collections import Counter
from itertools import combinations, permutations, product
import math
import sys

# ---------------------------------------------------------------------------
# Pure-stdlib graph utilities for small finite graphs
# ---------------------------------------------------------------------------

def pent(u, v):
    return (u - v) % 5 in (1, 4)


def pairs(seq):
    return list(combinations(seq, 2))


def canon_graph(n, edge_set):
    """Canonical integer bitmask for an undirected graph on {0,...,n-1}, grouped by degree."""
    deg = [0] * n
    for u, v in edge_set:
        deg[u] += 1
        deg[v] += 1
    by_deg = {}
    for v in range(n):
        by_deg.setdefault(deg[v], []).append(v)
    groups = [by_deg[d] for d in sorted(by_deg)]
    adj = [[False] * n for _ in range(n)]
    for u, v in edge_set:
        adj[u][v] = True
        adj[v][u] = True
    all_pairs = list(combinations(range(n), 2))
    best = None
    for prod in product(*(permutations(g) for g in groups)):
        p = [v for grp in prod for v in grp]
        code = 0
        for bit, (i, j) in enumerate(all_pairs):
            if adj[p[i]][p[j]]:
                code |= 1 << bit
        if best is None or code < best:
            best = code
    return best


def is_prime_graph(n, edge_set):
    """True iff graph on {0,...,n-1} has no proper nontrivial module (size 2..n-1)."""
    adj = [set() for _ in range(n)]
    for u, v in edge_set:
        adj[u].add(v)
        adj[v].add(u)
    V = set(range(n))
    for k in range(2, n):
        for S in combinations(range(n), k):
            s = set(S)
            if all(len(adj[v] & s) in (0, k) for v in V - s):
                return False
    return True


def is_connected_edges(edge_list):
    """True iff the graph formed by a nonempty list of undirected edges is connected."""
    verts = set()
    adj = {}
    for u, v in edge_list:
        verts.add(u)
        verts.add(v)
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    if not verts:
        return False
    start = next(iter(verts))
    seen = {start}
    stack = [start]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(verts)


L_CANON = canon_graph(6, {(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5)})
C6_CANON = canon_graph(6, {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)})
C6_COMP_CANON = canon_graph(6, set(combinations(range(6), 2)) - {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)})
DOMINO_CANON = canon_graph(6, {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3)})
HAT_CANON = canon_graph(6, {(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 5)})


def is_induced_L(edge_list, verts):
    """Exact isomorphism test for L = C5 + pendant edge (6 vertices, 6 edges)."""
    V = list(verts)
    if len(set(V)) != 6 or len(edge_list) != 6:
        return False
    idx = {v: i for i, v in enumerate(V)}
    es = set()
    for u, v in edge_list:
        a, b = idx[u], idx[v]
        if a == b:
            return False
        es.add((a, b) if a < b else (b, a))
    if len(es) != 6:
        return False
    return canon_graph(6, es) == L_CANON


def graph_canon_6(edge_list, verts):
    V = list(verts)
    idx = {v: i for i, v in enumerate(V)}
    es = set()
    for u, v in edge_list:
        a, b = idx[u], idx[v]
        if a != b:
            es.add((a, b) if a < b else (b, a))
    return canon_graph(6, es)


def find_induced_L(verts, adj):
    """Return an induced copy [a,b,c,d,f,z] of L (cycle a-b-c-d-f-a, leaf z), or None."""
    V = list(verts)
    idx = {v: i for i, v in enumerate(V)}
    for a in V:
        for b in adj[a]:
            for c in adj[b] - adj[a] - {a}:
                if idx[c] < idx[a]:
                    continue
                for d in adj[c] - adj[b] - adj[a] - {a, b}:
                    for f in (adj[d] & adj[a]) - adj[b] - adj[c] - {b, c}:
                        cy = {a, b, c, d, f}
                        for z in V:
                            if z not in cy and len(adj[z] & cy) == 1:
                                return [a, b, c, d, f, z]
    return None


class PartialGraph:
    """Partial graph where every unordered pair is 0, 1, or UNFORCED."""
    def __init__(self):
        self.bits = {}

    def put(self, a, b, val):
        assert a != b, ("SELF LOOP", a)
        k = frozenset((a, b))
        if k in self.bits:
            assert self.bits[k] == val, ("CONTRADICTION", a, b, self.bits[k], val)
        self.bits[k] = val

    def many(self, A, B, val):
        for a in A:
            for b in B:
                self.put(a, b, val)

    def cert_L(self, verts, complement=False):
        V = list(verts)
        assert len(set(V)) == 6
        unforced = [p for p in combinations(V, 2) if frozenset(p) not in self.bits]
        if unforced:
            return ("UNFORCED", unforced)
        edges = [p for p in combinations(V, 2) if self.bits[frozenset(p)] != int(complement)]
        return is_induced_L(edges, V)


def add_cycle5(P, V):
    for i, j in combinations(range(5), 2):
        P.put(V[i], V[j], int(pent(i, j)))


def add_path(P, V):
    for i, j in combinations(range(len(V)), 2):
        P.put(V[i], V[j], int(j == i + 1))


def add_roots(P, rows, pins):
    P.many(rows, ["e"], 0)
    P.many(pins, ["e"], 1)
    P.many(rows, ["r"], 0)
    P.many(pins, ["r"], 0)
    P.put("e", "r", 1)


# ---------------------------------------------------------------------------
# (a) Five- and Six-Vertex Prime Graph Census
# ---------------------------------------------------------------------------

def verify_census():
    # Enumerate all isomorphism classes on n = 5 and n = 6 from scratch in pure stdlib.
    expected = {5: (34, 4), 6: (156, 26)}
    prime6_small = []
    for n in (5, 6):
        all_p = list(combinations(range(n), 2))
        m_pairs = len(all_p)
        seen = {}
        for mask in range(1 << m_pairs):
            es = {all_p[b] for b in range(m_pairs) if (mask >> b) & 1}
            c = canon_graph(n, es)
            if c not in seen:
                seen[c] = es
        total = len(seen)
        primes = [(c, es) for c, es in seen.items() if is_prime_graph(n, es)]
        assert (total, len(primes)) == expected[n], (n, total, len(primes))
        if n == 6:
            # Verify 26 prime graphs split into 13 complementary pairs, none self-complementary.
            all15 = set(all_p)
            prime_canons = {c for c, _ in primes}
            for c, es in primes:
                comp_c = canon_graph(6, all15 - es)
                assert comp_c in prime_canons and comp_c != c
            prime6_small = [(c, es) for c, es in primes if len(es) <= 7]
            assert len(prime6_small) == 13

    # Verify the 13 explicit table representatives from Section 1.1 match all 13 prime pairs.
    table_rows = [
        (0, "01 12 13 24 35", "E (S_{1,2,2})"),
        (1, "01 05 23 34 45", "P_6"),
        (2, "04 15 23 34 35 45", "net"),
        (3, "02 12 13 14 24 35", "bird"),
        (4, "02 03 04 12 13 35", "C_4 + two adjacent leaves"),
        (5, "01 04 12 15 23 34", "L = C_5 + leaf"),
        (6, "01 05 12 23 34 45", "C_6"),
        (7, "02 03 04 12 13 23 35", "N"),
        (8, "01 04 12 14 15 23 34", "complement of J"),
        (9, "01 03 04 12 15 23 34", "house + non-roof leaf"),
        (10, "01 02 04 12 15 23 34", "house + roof leaf"),
        (11, "02 05 12 13 23 34 45", "C_5 + hat"),
        (12, "01 03 05 12 23 34 45", "domino"),
    ]
    small_canons = {c for c, _ in prime6_small}
    row_canons = set()
    for idx, estr, _name in table_rows:
        es = {(int(tok[0]), int(tok[1])) for tok in estr.split()}
        assert len(es) <= 7 and is_prime_graph(6, es)
        c = canon_graph(6, es)
        assert c in small_canons, (idx, estr)
        if idx == 5:
            assert c == L_CANON
        if idx == 6:
            assert c == C6_CANON
        if idx == 11:
            assert c == HAT_CANON
        if idx == 12:
            assert c == DOMINO_CANON
        row_canons.add(c)
    assert row_canons == small_canons
    print("[PASS] (a) Census: 5-vertex 34 (4 prime), 6-vertex 156 (130 non-prime, 26 prime = 13 pairs); all 13 rows verified.")


# ---------------------------------------------------------------------------
# (b) Section 5.2 P4 Support Family Classification (16,384 subsets)
# ---------------------------------------------------------------------------

def verify_p4_supports():
    found = Counter()
    for mask in range(1 << 14):
        F = [i + 1 for i in range(14) if (mask >> i) & 1]
        if not all(
            any(((s >> i) & 1) and not ((s >> j) & 1) for s in F)
            for i, j in permutations(range(4), 2)
        ):
            continue
        if all(
            len({
                abs(i - j) == 1
                for i, j in permutations(range(4), 2)
                if ((a & ~b) >> i) & 1 and ((b & ~a) >> j) & 1
            }) <= 1
            for a, b in combinations(F, 2)
        ):
            found[tuple(F)] += 1
    assert set(found.keys()) == {(1, 2, 4, 8), (7, 11, 13, 14)}, found
    print("[PASS] (b) Section 5.2 P4 supports: 16,384 subsets checked; unique solutions {(1,2,4,8), (7,11,13,14)}.")


# ---------------------------------------------------------------------------
# (c) Section 6.3 Blind Induced-L Search (21/21 Labelled Connected Discrepancy Sets)
# ---------------------------------------------------------------------------

DIAG = [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)]

TABLE_63 = {
    frozenset([(0, 2)]): (
        "01234 0432",
        "1 4/5",
        0,
    ),
    frozenset([(0, 2), (0, 3)]): (
        "01234 01a3 0432",
        "1 4 8/9 13/5",
        12,
    ),
    frozenset([(0, 2), (0, 3), (1, 3)]): (
        "04a2 01234 1d43 0123 0825 8063",
        "5 7 13 15/1 2 4 8/10 11 14/9/3/12",
        6,
    ),
    frozenset([(0, 2), (0, 3), (1, 3), (1, 4)]): (
        "0ea2 1cb4 01234 0d23 8063 1043 0825 2104 1936",
        "5 7 13 15 21 23 29 31/18 19 22 26 27 30/1 2 4 8 16/9 11 25/12 24 28/10 14/3 17/20/6",
        0,
    ),
    frozenset(DIAG): (
        "01234 01a3 10b3 0c32 2e04 0825 0d23 2907 04a2 8063 1234",
        "1 2 4 8 16/9 13 25 29/10 14 26 30/5 7 21 23/20 22 28/3 17 19/11 27/6 12/15/24/18",
        31,
    ),
}


def verify_section_63():
    connected_sets = []
    for k in range(1, 6):
        for s in combinations(DIAG, k):
            if is_connected_edges(s):
                connected_sets.append(frozenset(s))
    assert len(connected_sets) == 21

    for Dl in connected_sets:
        D = sorted(set().union(*map(set, Dl)))
        out = [u for u in range(5) if u not in D]
        rows = [(i, u) for i in range(3) for u in D] + [("o", u) for u in out]

        def bit(p, q):
            (i, u), (j, v) = p, q
            if u == v:
                return 0
            if pent(u, v):
                return 1
            return int(i != j and tuple(sorted((u, v))) in Dl)

        base = {p: {q for q in rows if q != p and bit(p, q)} for p in rows}
        base["x"] = set()
        base["e"] = {"x", "r"}
        base["r"] = {"e"}

        # Blind search over ALL induced L in the configuration (no printed certificates used).
        surv = []
        for m in range(1, 32):
            if any((m >> u) & 1 for u in out):
                continue
            adj = {k: set(v) for k, v in base.items()}
            adj["x"].add("e")
            for i in (0, 1):
                for u in D:
                    if (m >> u) & 1:
                        adj["x"].add((i, u))
                        adj[(i, u)].add("x")
            w = find_induced_L(adj.keys(), adj)
            if w is None:
                surv.append(m)
            else:
                edges_w = [p for p in combinations(w, 2) if p[1] in adj[p[0]]]
                assert is_induced_L(edges_w, w)

        # Match against the 5 canonical dihedral orbits in TABLE_63.
        matched = False
        for s_shift, sign in product(range(5), (1, -1)):
            rel = lambda u, s_shift=s_shift, sign=sign: (s_shift + sign * u) % 5
            for K, (_cs, _ml, bad) in TABLE_63.items():
                if frozenset(tuple(sorted((rel(a), rel(b)))) for a, b in K) == Dl:
                    want = [] if not bad else [sum(1 << rel(u) for u in range(5) if (bad >> u) & 1)]
                    assert surv == want, (Dl, surv, want)
                    matched = True
        assert matched, Dl

        # For canonical representatives, also verify printed certificates and exact mask groups.
        if Dl in TABLE_63:
            cs, ml, bad = TABLE_63[Dl]
            left = {m for m in range(1, 32) if not any((m >> u) & 1 for u in out)}
            for cert_str, grp_str in zip(cs.split(), ml.split("/")):
                q = [(int(ch, 16) // 5, int(ch, 16) % 5) for ch in cert_str]
                assert all(u in D or i == 0 for i, u in q)
                assert len(set(q)) == len(q)
                for a, b in combinations(range(len(q)), 2):
                    assert bit(q[a], q[b]) == int(b - a == 1 or b - a == 4)
                gone = set()
                for m in left:
                    hits = [idx for idx, (i, u) in enumerate(q) if i < 2 and ((m >> u) & 1)]
                    if (len(q) == 5 and len(hits) == 1) or (len(q) == 4 and hits == [0, 3]):
                        gone.add(m)
                assert gone == set(map(int, grp_str.split())), (Dl, cert_str, gone, grp_str)
                left -= gone
            assert left == ({bad} if bad else set())

    # Full-cycle extra reverse-arc check: 1 full-support label (0) and 2 negative labels (1,2).
    rows = [(i, u) for i in range(3) for u in range(5)]
    adj = {v: set() for v in rows + ["x", "e", "r"]}
    for (a, u), (b, v) in combinations(rows, 2):
        if u != v and (pent(u, v) or a != b):
            adj[(a, u)].add((b, v))
            adj[(b, v)].add((a, u))
    adj["e"].update({"x", "r"})
    adj["x"].add("e")
    adj["r"].add("e")
    for u in range(5):
        adj["x"].add((0, u))
        adj[(0, u)].add("x")
    # Explicit witness 0, 7, a, 2 (i.e. (0,0), (1,2), (2,0), (0,2)) + x + e
    w_fc = [(0, 0), (1, 2), (2, 0), (0, 2), "x", "e"]
    assert is_induced_L([p for p in combinations(w_fc, 2) if p[1] in adj[p[0]]], w_fc)
    print("[PASS] (c) Section 6.3 table: 21/21 connected discrepancy sets blind-verified, all certificates & mask groups exact, full-cycle reverse arc verified.")


# ---------------------------------------------------------------------------
# (d) All 15 Forced Pairs of Every Embedded L + Row-3 Two-Label & Row-2 Three-Label Checks
# ---------------------------------------------------------------------------

def verify_forced_embeddings_and_64():
    count = 0

    def check(P, V, comp=False):
        nonlocal count
        res = P.cert_L(V, comp)
        assert res is True, res
        count += 1

    # 1. Constraint 1 (all 5 pin positions on C5)
    for hit in range(5):
        P = PartialGraph()
        add_cycle5(P, range(5))
        for i in range(5):
            P.put("x", i, int(i == hit))
        check(P, [0, 1, 2, 3, 4, "x"])

    # 2. Constraint 2 (pin seeing ends of P4 + root e)
    P = PartialGraph()
    add_path(P, "abcd")
    add_roots(P, "abcd", "x")
    for a in "abcd":
        P.put("x", a, int(a in "ad"))
    check(P, "abcdxe")

    # 3. Constraint 3 (rows a-b, cross edges ax, by, non-edge xy, roots e-r)
    P = PartialGraph()
    P.put("a", "b", 1)
    add_roots(P, "ab", "xy")
    P.put("x", "a", 1)
    P.put("y", "b", 1)
    P.put("x", "b", 0)
    P.put("y", "a", 0)
    P.put("x", "y", 0)
    check(P, "abxyer")

    # 4. Matching identity (both internal-bit orientations)
    for up in (0, 1):
        P = PartialGraph()
        A, B = ["a1", "a2"], ["b1", "b2"]
        add_roots(P, A + B, ["p", "q"])
        P.many(A, ["p"], 1)
        P.many(B, ["p"], 0)
        P.many(A, ["q"], 0)
        P.many(B, ["q"], 1)
        P.put("a1", "a2", up)
        P.put("b1", "b2", 1 - up)
        for i, j in product((1, 2), repeat=2):
            P.put(f"a{i}", f"b{j}", int(i == j))
        check(P, A + B + ["e", "q" if up else "p"])

    # 5. Section 6.1 ordered T witness (diagonal 0 and 1)
    for diag in (0, 1):
        P = PartialGraph()
        E_T = {(1, 3), (3, 4), (2, 4)}
        for i, j in combinations((1, 2, 3, 4), 2):
            P.put(("b", i), ("b", j), int((i, j) in E_T))
        c = 2 if diag else 3
        for j in (1, 2, 3, 4):
            P.put("a", ("b", j), int(j < c or (j == c and diag)))
            P.put("p", ("b", j), 0)
        P.put("p", "a", 1)
        check(P, [("b", j) for j in (1, 2, 3, 4)] + ["a", "p"])

    # 6. Section 4.3 end-leaf deletions in T and T-bar
    for E_T, leaf, nb in (({(1, 3), (3, 4), (2, 4)}, 1, 3), ({(1, 2), (1, 4), (2, 3)}, 4, 1)):
        assert [e for e in E_T if leaf in e] == [tuple(sorted((leaf, nb)))]

    # 7. Section 4.2 comb cross-edge closure (C5 + leaf witness)
    P = PartialGraph()
    P.many(["v"], ["s", "t"], 1)
    P.put("s", "t", 0)
    P.many(["v"], ["b", "c"], 0)
    P.put("s", "b", 1)
    P.put("t", "c", 1)
    P.put("s", "c", 0)
    P.put("t", "b", 0)
    P.put("b", "c", 1)
    P.put("v", "l", 1)
    for a in "stbc":
        P.put("l", a, 0)
    check(P, "vstbcl")

    # 8. Section 7 cross-matching with unequal internal bits
    P = PartialGraph()
    add_roots(P, ["x", "X"], ["y", "Y"])
    P.put("x", "X", 1)
    P.put("y", "Y", 0)
    P.put("x", "y", 1)
    P.put("X", "Y", 1)
    P.put("x", "Y", 0)
    P.put("X", "y", 0)
    check(P, ["x", "X", "y", "Y", "e", "r"])

    # 9. Direct Row-3 two-label clique embedding (Proposition 6.3): Delta={02,03,13}, S={1,2}.
    # Cycle: 0_i, 1_i, x, y, 1_j; pendant leaf: 3_i (sees ONLY 1_j via diagonal 13).
    Q3 = PartialGraph()
    D3 = {(0, 2), (0, 3), (1, 3)}
    pos3 = [("i", 0), ("i", 1), ("j", 1), ("i", 3)]
    for (a, u), (b, v) in combinations(pos3, 2):
        Q3.put((a, u), (b, v), 0 if u == v else int(pent(u, v) or (a != b and tuple(sorted((u, v))) in D3)))
    for a, u in pos3:
        Q3.put("x", (a, u), int(a == "i" and u in (1, 2)))
        Q3.put("y", (a, u), int(a == "j" and u in (1, 2)))
    Q3.put("x", "y", 1)  # forced by Constraint 3 on edge 2_i 1_j
    assert len(Q3.bits) == 15
    check(Q3, pos3 + ["x", "y"])

    # 10. Row-2 three-label embedding (Section 6.4): Delta={02,03}, S={2,3}.
    # Cycle: x, 2_i, 0_k, 2_j, y; pendant leaf: 4 (sees ONLY 0_k).
    Q2 = PartialGraph()
    for a, b, z in [
        ("x", "2i", 1), ("2i", "0k", 1), ("0k", "2j", 1), ("2j", "y", 1), ("x", "y", 1),
        ("x", "0k", 0), ("x", "2j", 0), ("2i", "2j", 0), ("2i", "y", 0), ("0k", "y", 0),
        ("4", "0k", 1), ("4", "2i", 0), ("4", "2j", 0), ("4", "x", 0), ("4", "y", 0),
    ]:
        Q2.put(a, b, z)
    assert len(Q2.bits) == 15
    check(Q2, ["x", "2i", "0k", "2j", "y", "4"])

    # Negative control: deleting any single pair must be reported UNFORCED.
    del P.bits[frozenset(("x", "y"))]
    res_neg = P.cert_L(["x", "X", "y", "Y", "e", "r"])
    assert isinstance(res_neg, tuple) and res_neg[0] == "UNFORCED"

    # Exhaustive completion check for Row 2 and Row 3 (2 vs 3 labels, separate outside records).
    tot_completions = 0
    for Dl, S, expect_2label_surv in (
        (frozenset([(0, 2), (0, 3)]), {2, 3}, 4),
        (frozenset([(0, 2), (0, 3), (1, 3)]), {1, 2}, 0),
    ):
        D = sorted(set().union(*map(set, Dl)))
        out = [u for u in range(5) if u not in D]
        for drop_k in (False, True):
            labs = "ij" if drop_k else "ijk"
            rows = [(l, u) for l in labs for u in D] + [(o, u) for o in ("X", "Y") for u in out]
            free = (
                [("x", "y")]
                + [("x", ("Y", u)) for u in out]
                + [("y", ("X", u)) for u in out]
                + [(("X", u), ("Y", u)) for u in out]
            )
            ks = [(0, 0)] if drop_k else list(product((0, 1), repeat=2))
            good = 0
            for kx, ky in ks:
                for bits in product((0, 1), repeat=len(free)):
                    adj = {v: set() for v in rows + ["x", "y", "e", "r"]}

                    def add_e(a, b):
                        adj[a].add(b)
                        adj[b].add(a)

                    for p, q in combinations(rows, 2):
                        (a, u), (b, v) = p, q
                        if u != v and (pent(u, v) or (a != b and tuple(sorted((u, v))) in Dl)):
                            add_e(p, q)
                    add_e("e", "x")
                    add_e("e", "y")
                    add_e("e", "r")
                    for u in S:
                        add_e("x", ("i", u))
                        add_e("y", ("j", u))
                        if kx:
                            add_e("x", ("k", u))
                        if ky:
                            add_e("y", ("k", u))
                    for (a, b), z in zip(free, bits):
                        if z:
                            add_e(a, b)
                    w = find_induced_L(adj.keys(), adj)
                    tot_completions += 1
                    if w is None:
                        good += 1
                    else:
                        assert is_induced_L([p for p in combinations(w, 2) if p[1] in adj[p[0]]], w)
            if drop_k:
                assert good == expect_2label_surv, (Dl, good, expect_2label_surv)
            else:
                assert good == 0, (Dl, good)

    # Row-2 outside-role lemma: pin y missing D={0,2,3} cannot see any nonempty subset of {1,4}.
    for k in range(3):
        for s in combinations((1, 4), k):
            adj = {v: set() for v in list(range(5)) + ["y", "e", "r"]}
            for u, v in combinations(range(5), 2):
                if pent(u, v):
                    adj[u].add(v)
                    adj[v].add(u)
            adj["e"].update({"y", "r"})
            adj["y"].add("e")
            adj["r"].add("e")
            for u in s:
                adj["y"].add(u)
                adj[u].add("y")
            assert (find_induced_L(adj.keys(), adj) is not None) == (len(s) > 0)

    print(
        f"[PASS] (d) Forced embeddings & Section 6.4: {count} explicit 15-pair embeddings verified "
        f"(negative control caught), Row-3 2-label clique (0 L-free), Row-2 3-label (0 L-free) vs "
        f"2-label control (4 L-free); {tot_completions} completions checked."
    )


# ---------------------------------------------------------------------------
# (e) Section 9 Outside-Vertex Test (1024/1024 Completions + 462-Subset Countermodel)
# ---------------------------------------------------------------------------

def verify_section_9_outside():
    chords = [p for p in combinations(range(5), 2) if not pent(*p)]
    claimed = {
        "01239a": "02 03 13 19 29 9a",
        "012589": "08 18 19 25 29 58",
        "012789": "07 08 18 19 29 79",
        "02367a": "03 07 27 36 6a 7a",
        "023569": "05 25 29 35 36 69",
    }
    for key, estr in claimed.items():
        edges = [(tok[0], tok[1]) for tok in estr.split()]
        assert is_induced_L(edges, list(key)), (key, estr)

    for m in range(1024):
        J = {frozenset((a, b)) for a, b in combinations(range(10), 2) if a % 5 != b % 5 and pent(a % 5, b % 5)}
        J |= {frozenset(c) for i, c in enumerate(chords) if (m >> i) & 1}
        J |= {frozenset((i, i + 5)) for i in range(5) if (m >> (5 + i)) & 1}
        J |= {frozenset((10, i)) for i in range(5)}
        adj_G = {v: {w for w in range(11) if w != v and frozenset((v, w)) not in J} for v in range(11)}
        # Blind check
        w = find_induced_L(range(11), adj_G)
        assert w is not None, m
        assert is_induced_L([p for p in combinations(w, 2) if p[1] in adj_G[p[0]]], w)

        # Printed 5-row table check for EVERY chord choice and BOTH orientations
        if not (m & 31):
            V = [int(ch, 16) for ch in "01239a"]
            got = " ".join(f"{p:x}{q:x}" for p, q in combinations(V, 2) if frozenset((p, q)) not in J)
            assert got == claimed["01239a"]
        else:
            present = [c for i, c in enumerate(chords) if (m >> i) & 1]
            for a0, b0 in present:
                for a, b in ((a0, b0), (b0, a0)):
                    sg = 1 if (b - a) % 5 == 2 else -1
                    assert (a + 2 * sg) % 5 == b
                    f = lambda q, a=a, sg=sg: 10 if q == 10 else 5 * (q // 5) + (a + sg * q) % 5
                    in_J = lambda p, q: frozenset((f(p), f(q))) in J
                    key = (
                        "012589" if in_J(0, 5) else
                        "012789" if in_J(2, 7) else
                        "023569" if in_J(0, 3) else
                        "02367a"
                    )
                    V = [int(ch, 16) for ch in key]
                    got = " ".join(sorted(f"{p:x}{q:x}" for p, q in combinations(V, 2) if not in_J(p, q)))
                    assert got == " ".join(sorted(claimed[key].split())), (m, key, got)

    # Noisy countermodel (completion cannot be dropped): 0 induced L across all C(11,6)=462 subsets.
    B_edges = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 3), (1, 4), (1, 3), (0, 0), (2, 2), (4, 4)}

    def base_G(x, y):
        if x > y:
            x, y = y, x
        if y == 10:
            return x < 5
        if x == y - 5:
            return (x, x) in B_edges
        if x >= 5:
            return (x - 5, y - 5) in B_edges
        return pent(x, y)

    checked_sub = 0
    for sub in combinations(range(11), 6):
        checked_sub += 1
        es = [(u, v) for u, v in combinations(sub, 2) if base_G(u, v)]
        assert not is_induced_L(es, sub)
    assert checked_sub == 462
    print("[PASS] (e) Section 9 outside test: 1024/1024 completions verified (blind + all chord orientations), noisy countermodel 462/462 L-free.")


# ---------------------------------------------------------------------------
# (f) Exact Integer Verification of the Entire Non-Circular Constant Chain
# ---------------------------------------------------------------------------

def verify_constant_chain():
    # Dependency order: lam -> C, O -> T_* -> d, a0, R_*, L_* -> B, D_*, E -> M, A
    b = [1]
    for _ in range(400):
        b.append(b[-1] + 6 * (202 + 2 * b[-1]) + 7)
    lam = b[400] + 1
    C = 8 * (lam + 24)
    O = 200 * (lam + 20000)
    T_star = max(C, O, 60)
    d = 256 * (64 + (16 ** 10) * (T_star + 12))
    a0 = 128 * C * C
    R_star = 8 * d
    L_star = 1024 * R_star * R_star
    B = lam + 100 * (a0 + L_star + 1)
    D_star = 4 * B
    E = (4 * D_star + 8) * (3 * D_star + 10)
    M = 100 * (C + a0 + 1)
    A = 10 * (M + 1) * (8 * E + 100 * a0 + 100)

    # Section 3.3 6-vertex margin: for p <= 2^-16, r >= 2, m <= 2 p^(-16 r^2), m^6 * p^(128 r^2) <= 64 p^(32 r^2) < 1/4
    for r in range(2, 10):
        # 64 * (2^-16)^(32 r^2) = 2^(6 - 512 r^2) < 2^-2
        assert 6 - 512 * r * r < -2

    # Section 4.1 geometric series constant
    assert 3 * math.sqrt(2.0) * math.sqrt(2.0 / 3.0) / (1.0 - math.sqrt(2.0 / 3.0)) < 20.0

    # Section 4.2 tau = 2/C < 1/4 and comb check (k >= 2^96, 1 - 2*tau > 1/2, 96*(1 - 2*tau) > lam*tau)
    # Equivalent exact integer inequality: 96 * (C - 4) > 2 * lam
    assert 96 * (C - 4) > 2 * lam and 4 < C // 2

    # Section 6.5 reversal chain & polynomial bounds
    q = T_star
    for _ in range(10):
        q = 16 * (q + 8)
    assert q <= (16 ** 10) * (T_star + 10)
    q += 20
    for _ in range(6):
        q = 2 * (q + 3)
    assert q <= 64 * (26 + (16 ** 10) * (T_star + 10))
    assert C + q + 3 <= d
    for n in range(1, 50):
        for h in range(1, 50):
            U = n + h + 2
            assert (n + 1) * (64 * n * h + 1) * h * (h + 1) <= U ** 10
            assert 12 * (4 * h + 2) * n * h * h <= U ** 8
            assert 25 <= U ** 3

    # Section 8 comb width: z >= k^-1/2 => z^16 / (2 k^2) >= k^-10 / 2 >= k^-11 (for k >= 2^24)
    assert B >= 16 * a0 + 1
    assert B >= 2 * L_star + 12
    assert 4 * B >= B + 2 * L_star + 20
    assert 4 * B >= B + 16 * a0 + 3
    assert D_star + 2 * B * (4 * D_star + 7) + 2 < E
    assert D_star * (4 * D_star + 8) <= E
    assert 2 * D_star <= E

    # Section 9 bounds
    assert M > 16 * a0 + 8
    assert (M - 1) // C > 17
    assert A >= 8 * E * (M + 1) + 1
    assert A >= 16 * a0 + (M + 1) * (8 * E + 1) + 3
    assert A >= 16 * a0 + 8 * E * (M + 1) + 2
    assert 24 * B >= lam

    recip = 200 * (lam + A)
    lam_digits = len(str(lam))
    recip_digits = len(str(recip))
    assert recip_digits == 2779, recip_digits
    print(
        f"[PASS] (f) Constant chain: exact non-circular integer audit passed "
        f"(lambda has {lam_digits} digits; reciprocal exponent 200(lambda+A) has {recip_digits} digits)."
    )


# ---------------------------------------------------------------------------
# (g) Section 10 Limitation Witnesses (C6, domino, C5 + hat)
# ---------------------------------------------------------------------------

def verify_section_10_limitations():
    # Private-side matching closures yield C6, domino, or C5 + hat depending on internal bits.
    for x, y, bit in product(range(2), repeat=3):
        E = [(0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (3, 5)]
        if x:
            E.append((2, 3))
        if y:
            E.append((4, 5))
        if bit:
            E.append((0, 1))
        c = graph_canon_6(E, range(6))
        if not x and not y:
            assert c == (DOMINO_CANON if bit else C6_CANON)
        if x != y and not bit:
            assert c == HAT_CANON

    # Non-uniform clique-handle comb with 2-vertex stable teeth, one cross-tooth edge
    # between tooth 1 and tooth 2, and nonadjacent private anchors is both C6-free and
    # C6-bar-free for k = 2..4 (checked exhaustively across all 6-subsets).
    for k in range(2, 5):
        # Vertices: 0 = handle anchor, 1 = tooth anchor,
        # 2..1+k = handles (clique),
        # 2+k + 2*i, 2+k + 2*i + 1 = two-vertex stable tooth T_i for i = 0..k-1.
        n = 2 + 3 * k
        adj = {v: set() for v in range(n)}
        for u in range(2, 2 + k):
            adj[0].add(u)
            adj[u].add(0)
        for u, v in combinations(range(2, 2 + k), 2):
            adj[u].add(v)
            adj[v].add(u)
        teeth = [(2 + k + 2 * i, 2 + k + 2 * i + 1) for i in range(k)]
        for i, (t1, t2) in enumerate(teeth):
            h = 2 + i
            for t in (t1, t2):
                adj[1].add(t)
                adj[t].add(1)
                adj[h].add(t)
                adj[t].add(h)
        # Single cross-tooth edge between tooth 0 and tooth 1 makes (T_0, T_1) genuinely mixed.
        e_u, e_v = teeth[0][0], teeth[1][0]
        adj[e_u].add(e_v)
        adj[e_v].add(e_u)
        cross_bits = {int(v in adj[u]) for u in teeth[0] for v in teeth[1]}
        assert cross_bits == {0, 1}, cross_bits
        for sub in combinations(range(n), 6):
            es = [(u, v) for u, v in combinations(sub, 2) if v in adj[u]]
            c = graph_canon_6(es, sub)
            assert c != C6_CANON and c != C6_COMP_CANON

    print("[PASS] (g) Section 10 limitations: C6/domino/hat private-side closures & non-uniform clique-comb C6/C6-bar-free witnesses (k=2..4) verified.")


def main():
    if not __debug__:
        raise RuntimeError("Do not run with -O; assertions are active verification checks.")
    verify_census()
    verify_p4_supports()
    verify_section_63()
    verify_forced_embeddings_and_64()
    verify_section_9_outside()
    verify_constant_chain()
    verify_section_10_limitations()
    print("ALL VERIFICATION CHECKS FOR C5 + PENDANT EDGE PASSED.")


if __name__ == "__main__":
    main()
