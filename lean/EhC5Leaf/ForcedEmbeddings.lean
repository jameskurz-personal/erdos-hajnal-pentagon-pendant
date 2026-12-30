module

public import EhC5Leaf.CoreDefs

/-!
# Pillar 1: Forced 15-Pair Induced Embeddings of `L = C_5 + leaf` (§§5–6)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proves in an arbitrary simple graph `(V, adj)` that every forced-pair configuration in §§5–6
induces a genuine copy of `L = C_5 + leaf`, checking all 15 unordered pairs explicitly:

1. `constraint1_forces_L`: a pin seeing precisely one vertex of an induced pentagon.
2. `constraint2_forces_L`: a pin seeing precisely the ends of an induced `P_4`, plus root `e`.
3. `constraint3_forces_L`: a row edge `ab` with matching cross edges `ax, by` to a pin non-edge
   `xy`, plus roots `e, r`.
4. `matching_identity_forces_L`: a cross matching between two row pairs with unequal internal bits
   and opposite-separating pins, plus root `e`.
5. `ordered_T_diag1_forces_L` & `ordered_T_diag0_forces_L`: the §6.1 ordered-`T` witness in both
   diagonal regimes.
6. `row3_two_label_clique_forces_L`: the simplified two-label clique embedding for Table Row 3
   (`Δ = {02,03,13}`, `S = {1,2}`): cycle `1_j, y, x, 1_i, 0_i` with leaf `3_i` (no outside role).
7. `row2_outside_role4_cannot_see_y`: the §6.4 outside-role exclusion for Row 2 (`Δ = {02,03}`):
   any pin `y` missing `D = {0,2,3}` at label `i` cannot see outside role `4` from any record.
8. `row2_three_label_forces_L`: the §6.4 three-label embedding for Row 2 (`Δ = {02,03}`,
   `S = {2,3}`): cycle `0_k, 2_j, y, x, 2_i` with leaf `4`.
9. `full_cycle_reverse_arc_forces_L`: the §6.4 full-cycle extra-arc witness (one full-support
   label and two negative labels).
-/

@[expose] public section

namespace EhC5Leaf

/-- Constraint 1 (§5): a pin `x` seeing precisely vertex `v0` of an induced pentagon induces `L`. -/
theorem constraint1_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {v0 v1 v2 v3 v4 x : V}
    (h_inj : Function.Injective ![v0, v1, v2, v3, v4, x])
    (h01 : adj v0 v1) (h12 : adj v1 v2) (h23 : adj v2 v3) (h34 : adj v3 v4) (h04 : adj v0 v4)
    (n02 : ¬ adj v0 v2) (n03 : ¬ adj v0 v3) (n13 : ¬ adj v1 v3) (n14 : ¬ adj v1 v4) (n24 : ¬ adj v2 v4)
    (hx0 : adj v0 x) (nx1 : ¬ adj v1 x) (nx2 : ¬ adj v2 x) (nx3 : ¬ adj v3 x) (nx4 : ¬ adj v4 x) :
    IsInducedL adj ![v0, v1, v2, v3, v4, x] :=
  isInducedL_of_pairs h_irrefl h_symm h_inj
    h01 h12 h23 h34 h04 hx0 n02 n03 n13 n14 nx1 n24 nx2 nx3 nx4

/-- Constraint 2 (§5): a pin `x` seeing precisely the ends `a, d` of an induced `P_4` `a-b-c-d`,
together with root `e` seeing `x` and missing `a, b, c, d`, induces `L`. -/
theorem constraint2_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {a b c d x e : V}
    (h_inj : Function.Injective ![x, a, b, c, d, e])
    (hab : adj a b) (hbc : adj b c) (hcd : adj c d)
    (nac : ¬ adj a c) (nad : ¬ adj a d) (nbd : ¬ adj b d)
    (hxa : adj x a) (nxb : ¬ adj x b) (nxc : ¬ adj x c) (hxd : adj x d)
    (hxe : adj x e) (nae : ¬ adj a e) (nbe : ¬ adj b e) (nce : ¬ adj c e) (nde : ¬ adj d e) :
    IsInducedL adj ![x, a, b, c, d, e] :=
  isInducedL_of_pairs h_irrefl h_symm h_inj
    hxa hab hbc hcd hxd hxe nxb nxc nac nad nae nbd nbe nce nde

/-- Constraint 3 (§5): row edge `ab`, pin non-edge `xy`, cross edges `ax, by` (non-edges `ay, bx`),
and roots `e, r` (`er` edge, `e` complete to `{x,y}` and anticomplete to `{a,b}`, `r` anticomplete
to `{a,b,x,y}`) induce `L`. -/
theorem constraint3_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {a b x y e r : V}
    (h_inj : Function.Injective ![e, x, a, b, y, r])
    (hab : adj a b) (nxy : ¬ adj x y)
    (hxa : adj x a) (hyb : adj y b) (nxb : ¬ adj x b) (nya : ¬ adj y a)
    (hex : adj e x) (hey : adj e y) (nea : ¬ adj e a) (neb : ¬ adj e b)
    (her : adj e r) (nxr : ¬ adj x r) (nar : ¬ adj a r) (nbr : ¬ adj b r) (nyr : ¬ adj y r) :
    IsInducedL adj ![e, x, a, b, y, r] :=
  isInducedL_of_pairs h_irrefl h_symm h_inj
    hex hxa hab (h_symm _ _ hyb) hey her nea neb nxb nxy nxr (fun h => nya (h_symm _ _ h))
    nar nbr nyr

/-- Matching identity (§5): two row pairs `(a1,a2)` and `(b1,b2)` with cross matching `a1 b1, a2 b2`
and unequal internal bits (`a1 a2` edge, `b1 b2` non-edge), pin `q` seeing `b1, b2` and missing
`a1, a2`, and root `e` seeing `q` and missing all four rows, induce `L`. -/
theorem matching_identity_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {a1 a2 b1 b2 q e : V}
    (h_inj : Function.Injective ![q, b1, a1, a2, b2, e])
    (ha : adj a1 a2) (nb : ¬ adj b1 b2)
    (hm1 : adj b1 a1) (hm2 : adj a2 b2) (nc1 : ¬ adj b1 a2) (nc2 : ¬ adj a1 b2)
    (hqb1 : adj q b1) (hqb2 : adj q b2) (nqa1 : ¬ adj q a1) (nqa2 : ¬ adj q a2)
    (hqe : adj q e) (nb1e : ¬ adj b1 e) (na1e : ¬ adj a1 e) (na2e : ¬ adj a2 e) (nb2e : ¬ adj b2 e) :
    IsInducedL adj ![q, b1, a1, a2, b2, e] :=
  constraint2_forces_L h_irrefl h_symm h_inj
    hm1 ha hm2 nc1 nb nc2 hqb1 nqa1 nqa2 hqb2 hqe nb1e na1e na2e nb2e

/-- Section 6.1 ordered-`T` witness (diagonal `1`): row `a` sees `b1, b2` and misses `b3, b4` on an
induced copy `b1, b2, b3, b4` of `T` (edges `13, 34, 24`), and pin `p` sees `a` and misses all `b_j`.
Cycle is `a, b1, b3, b4, b2` with pendant leaf `p` at `a`. -/
theorem ordered_T_diag1_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {b1 b2 b3 b4 a p : V}
    (h_inj : Function.Injective ![a, b1, b3, b4, b2, p])
    (h13 : adj b1 b3) (h34 : adj b3 b4) (h24 : adj b2 b4)
    (n12 : ¬ adj b1 b2) (n14 : ¬ adj b1 b4) (n23 : ¬ adj b2 b3)
    (ha1 : adj a b1) (ha2 : adj a b2) (na3 : ¬ adj a b3) (na4 : ¬ adj a b4)
    (hap : adj a p) (n1p : ¬ adj b1 p) (n2p : ¬ adj b2 p) (n3p : ¬ adj b3 p) (n4p : ¬ adj b4 p) :
    IsInducedL adj ![a, b1, b3, b4, b2, p] :=
  isInducedL_of_pairs h_irrefl h_symm h_inj
    ha1 h13 h34 (h_symm _ _ h24) ha2 hap na3 na4 n14 n12 n1p (fun h => n23 (h_symm _ _ h)) n3p n4p n2p

/-- Section 6.1 ordered-`T` witness (diagonal `0`): row `a` sees `b1, b2` and misses `b3, b4` on an
induced copy `b1, b2, b3, b4` of `T` (edges `13, 34, 24`), and pin `p` sees `a` and misses all `b_j`.
(Notice that the exact same adjacency pattern on `a` against `{b1,b2,b3,b4}` arises at label `2`
for diagonal `1` and at label `3` for diagonal `0`.) -/
theorem ordered_T_diag0_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {b1 b2 b3 b4 a p : V}
    (h_inj : Function.Injective ![a, b1, b3, b4, b2, p])
    (h13 : adj b1 b3) (h34 : adj b3 b4) (h24 : adj b2 b4)
    (n12 : ¬ adj b1 b2) (n14 : ¬ adj b1 b4) (n23 : ¬ adj b2 b3)
    (ha1 : adj a b1) (ha2 : adj a b2) (na3 : ¬ adj a b3) (na4 : ¬ adj a b4)
    (hap : adj a p) (n1p : ¬ adj b1 p) (n2p : ¬ adj b2 p) (n3p : ¬ adj b3 p) (n4p : ¬ adj b4 p) :
    IsInducedL adj ![a, b1, b3, b4, b2, p] :=
  ordered_T_diag1_forces_L h_irrefl h_symm h_inj
    h13 h34 h24 n12 n14 n23 ha1 ha2 na3 na4 hap n1p n2p n3p n4p

/-- Simplified Row-3 two-label clique embedding (§6.4): for `Δ = {02, 03, 13}` and `S = {1, 2}`,
two `Q`-nonadjacent labels `i, j` with pins `x, y` (already linked by `xy` via Constraint 3 on
`2_i 1_j`) directly yield an induced `L` on `{1_j, y, x, 1_i, 0_i, 3_i}` with NO outside role
and NO third label: cycle is `1_j, y, x, 1_i, 0_i`, leaf is `3_i` seeing only `1_j` via `13 ∈ Δ`. -/
theorem row3_two_label_clique_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {u0i u1i u3i u1j x y : V}
    (h_inj : Function.Injective ![u1j, y, x, u1i, u0i, u3i])
    -- Edges: 1_j-y, y-x, x-1_i, 1_i-0_i, 1_j-0_i (F-edge 01), 1_j-3_i (Δ-edge 13)
    (h1jy : adj u1j y) (hyx : adj y x) (hx1i : adj x u1i)
    (h1i0i : adj u1i u0i) (h1j0i : adj u1j u0i) (h1j3i : adj u1j u3i)
    -- Non-edges: 1_j-x (x negative at j), 1_j-1_i (Q-nonedge), y-1_i (y negative at i),
    -- y-0_i (0 ∉ S), y-3_i (3 ∉ S), x-0_i (0 ∉ S), x-3_i (3 ∉ S), 1_i-3_i (same label, 13 ∉ F),
    -- 0_i-3_i (same label, 03 ∉ F)
    (n1jx : ¬ adj u1j x) (n1j1i : ¬ adj u1j u1i) (ny1i : ¬ adj y u1i)
    (ny0i : ¬ adj y u0i) (ny3i : ¬ adj y u3i) (nx0i : ¬ adj x u0i)
    (nx3i : ¬ adj x u3i) (n1i3i : ¬ adj u1i u3i) (n0i3i : ¬ adj u0i u3i) :
    IsInducedL adj ![u1j, y, x, u1i, u0i, u3i] :=
  isInducedL_of_pairs h_irrefl h_symm h_inj
    h1jy hyx hx1i h1i0i h1j0i h1j3i
    n1jx n1j1i ny1i ny0i ny3i nx0i nx3i n1i3i n0i3i

/-- Outside-role exclusion for Row 2 (§6.4): on an induced pentagon `r0, r1, r2, r3, r4` where pin
`y` misses the `D`-roles `r0, r2, r3` (so `D = {0,2,3}`) and root `e` sees `y` and misses the
pentagon, if `y` sees `r4` then the graph contains an induced `L` (by Constraint 1 if `y` misses
`r1`, or by Constraint 2 on the path `r1-r2-r3-r4` if `y` sees `r1`). Hence in any `L`-free graph,
`¬ adj r4 y`. -/
theorem row2_outside_role4_cannot_see_y {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    (h_free : LFree adj)
    {r0 r1 r2 r3 r4 y e : V}
    (h_inj_c1 : Function.Injective ![r4, r0, r1, r2, r3, y])
    (h_inj_c2 : Function.Injective ![y, r1, r2, r3, r4, e])
    (h01 : adj r0 r1) (h12 : adj r1 r2) (h23 : adj r2 r3) (h34 : adj r3 r4) (h04 : adj r0 r4)
    (n02 : ¬ adj r0 r2) (n03 : ¬ adj r0 r3) (n13 : ¬ adj r1 r3) (n14 : ¬ adj r1 r4) (n24 : ¬ adj r2 r4)
    (ny0 : ¬ adj r0 y) (ny2 : ¬ adj r2 y) (ny3 : ¬ adj r3 y)
    (hye : adj y e) (n1e : ¬ adj r1 e) (n2e : ¬ adj r2 e) (n3e : ¬ adj r3 e) (n4e : ¬ adj r4 e) :
    ¬ adj r4 y := by
  intro hy4
  by_cases hy1 : adj r1 y
  · exact h_free ⟨![y, r1, r2, r3, r4, e],
      constraint2_forces_L h_irrefl h_symm h_inj_c2
        h12 h23 h34 n13 n14 n24
        (h_symm _ _ hy1) (fun h => ny2 (h_symm _ _ h)) (fun h => ny3 (h_symm _ _ h))
        (h_symm _ _ hy4) hye n1e n2e n3e n4e⟩
  · exact h_free ⟨![r4, r0, r1, r2, r3, y],
      constraint1_forces_L h_irrefl h_symm h_inj_c1
        (h_symm _ _ h04) h01 h12 h23 (h_symm _ _ h34)
        (fun h => n14 (h_symm _ _ h)) (fun h => n24 (h_symm _ _ h))
        n02 n03 n13 hy4 ny0 hy1 ny2 ny3⟩

/-- Row-2 three-label embedding (§6.4): for `Δ = {02, 03}` and `S = {2, 3}`, three `Q`-nonadjacent
labels `i, j, k` with pins `x, y` (`xy` forced by Constraint 3 on `2_i 3_j`) and outside role `4`
(missing `x` by choice of record and missing `y` by `row2_outside_role4_cannot_see_y`) yield an
induced `L` on `{0_k, 2_j, y, x, 2_i, 4}`: cycle `0_k, 2_j, y, x, 2_i`, leaf `4` at `0_k`. -/
theorem row2_three_label_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {u0k u2j y x u2i u4 : V}
    (h_inj : Function.Injective ![u0k, u2j, y, x, u2i, u4])
    -- Edges: 0_k-2_j (Δ-edge 02), 2_j-y (2 ∈ S), y-x (Constraint 3), x-2_i (2 ∈ S),
    -- 0_k-2_i (Δ-edge 02), 0_k-4 (F-edge 04)
    (h0k2j : adj u0k u2j) (h2jy : adj u2j y) (hyx : adj y x)
    (hx2i : adj x u2i) (h0k2i : adj u0k u2i) (h0k4 : adj u0k u4)
    -- Non-edges: 0_k-y (0 ∉ S), 0_k-x (0 ∉ S), 2_j-x (x negative at j), 2_j-2_i (Q-nonedge),
    -- 2_j-4 (42 ∉ F, 4 ∉ D), y-2_i (y negative at i), y-4 (outside-role lemma),
    -- x-4 (record omitting x), 2_i-4 (42 ∉ F, 4 ∉ D)
    (n0ky : ¬ adj u0k y) (n0kx : ¬ adj u0k x) (n2jx : ¬ adj u2j x)
    (n2j2i : ¬ adj u2j u2i) (n2j4 : ¬ adj u2j u4) (ny2i : ¬ adj y u2i)
    (ny4 : ¬ adj y u4) (nx4 : ¬ adj x u4) (n2i4 : ¬ adj u2i u4) :
    IsInducedL adj ![u0k, u2j, y, x, u2i, u4] :=
  isInducedL_of_pairs h_irrefl h_symm h_inj
    h0k2j h2jy hyx hx2i h0k2i h0k4
    n0ky n0kx n2jx n2j2i n2j4 ny2i ny4 nx4 n2i4

/-- Full-cycle extra reverse-arc witness (§6.4): when `Δ` is the full 5-cycle of diagonals, if
label `0` has full support for pin `x` and `Q`-nonadjacent labels `1, 2` are both negative for `x`,
then `0_0 - 2_1 - 0_2 - 2_0` is an induced `P_4` whose ends alone see `x`, yielding `L` with `e`. -/
theorem full_cycle_reverse_arc_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {u00 u21 u02 u20 x e : V}
    (h_inj : Function.Injective ![x, u00, u21, u02, u20, e])
    (h00_21 : adj u00 u21) (h21_02 : adj u21 u02) (h02_20 : adj u02 u20)
    (n00_02 : ¬ adj u00 u02) (n00_20 : ¬ adj u00 u20) (n21_20 : ¬ adj u21 u20)
    (hx00 : adj x u00) (nx21 : ¬ adj x u21) (nx02 : ¬ adj x u02) (hx20 : adj x u20)
    (hxe : adj x e) (n00e : ¬ adj u00 e) (n21e : ¬ adj u21 e) (n02e : ¬ adj u02 e) (n20e : ¬ adj u20 e) :
    IsInducedL adj ![x, u00, u21, u02, u20, e] :=
  constraint2_forces_L h_irrefl h_symm h_inj
    h00_21 h21_02 h02_20 n00_02 n00_20 n21_20 hx00 nx21 nx02 hx20 hxe n00e n21e n02e n20e

end EhC5Leaf
