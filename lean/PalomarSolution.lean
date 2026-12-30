module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
import EhC5Leaf

/-!
# The Erdős–Hajnal Conjecture for the Pentagon with a Pendant Edge — Palomar Solution

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Discharges all 20 declarations of `PalomarChallenge` directly from `EhC5Leaf` using pure
explicit term-mode forwarding wrappers, zero tactic blocks, zero `private` declarations,
zero `native_decide`, zero unproven placeholders, and strictly standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarEhC5Leaf

/-! ### Self-Contained Definitions Matching `PalomarChallenge` -/

def LAdj (i j : Fin 6) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 3, 4 | 4, 3 => true
  | 4, 0 | 0, 4 => true
  | 0, 5 | 5, 0 => true
  | _, _ => false

def IsInducedL {V : Type*} (adj : V → V → Prop) (f : Fin 6 → V) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin 6, adj (f i) (f j) ↔ LAdj i j = true

def HasInducedL {V : Type*} (adj : V → V → Prop) : Prop :=
  ∃ f : Fin 6 → V, IsInducedL adj f

def LFree {V : Type*} (adj : V → V → Prop) : Prop :=
  ¬ HasInducedL adj

def pentAdj (u v : Fin 5) : Bool :=
  let d := (u.val + 5 - v.val) % 5
  d == 1 || d == 4

def row63Delta (r : Fin 5) (u v : Fin 5) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  match r.val with
  | 0 => (a == 0 && b == 2)
  | 1 => (a == 0 && b == 2) || (a == 0 && b == 3)
  | 2 => (a == 0 && b == 2) || (a == 0 && b == 3) || (a == 1 && b == 3)
  | 3 => (a == 0 && b == 2) || (a == 0 && b == 3) || (a == 1 && b == 3) || (a == 1 && b == 4)
  | _ => (a == 0 && b == 2) || (a == 0 && b == 3) || (a == 1 && b == 3) ||
         (a == 1 && b == 4) || (a == 2 && b == 4)

def row63InD (r : Fin 5) (u : Fin 5) : Bool :=
  match r.val with
  | 0 => u.val == 0 || u.val == 2
  | 1 => u.val == 0 || u.val == 2 || u.val == 3
  | 2 => u.val == 0 || u.val == 1 || u.val == 2 || u.val == 3
  | _ => true

def row63Survivor (r : Fin 5) : Nat :=
  match r.val with
  | 0 => 0
  | 1 => 12
  | 2 => 6
  | 3 => 0
  | _ => 31

def row63SupportedNonempty (r : Fin 5) (mask : Fin 32) : Bool :=
  mask.val != 0 &&
    ((List.finRange 5).all fun u => !((mask.val >>> u.val) &&& 1 == 1) || row63InD r u)

def row63Adj (r : Fin 5) (mask : Fin 32) (p q : Fin 18) : Bool :=
  if p == q then false
  else if p.val == 17 || q.val == 17 then
    (p.val == 17 && q.val == 16) || (p.val == 16 && q.val == 17)
  else if p.val == 16 || q.val == 16 then
    (p.val == 16 && q.val == 15) || (p.val == 15 && q.val == 16)
  else if p.val == 15 || q.val == 15 then
    let v := if p.val == 15 then q.val else p.val
    let i := v / 5
    let u := v % 5
    (i < 2) && (((mask.val >>> u) &&& 1) == 1)
  else
    let i := p.val / 5
    let u : Fin 5 := ⟨p.val % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩
    let j := q.val / 5
    let v : Fin 5 := ⟨q.val % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩
    if u == v then false
    else pentAdj u v || (i != j && row63Delta r u v)

def isInducedL18 (adj : Fin 18 → Fin 18 → Bool) (w : Fin 6 → Fin 18) : Bool :=
  (List.finRange 6).all fun i =>
    (List.finRange 6).all fun j =>
      ((i == j) == (w i == w j)) && (adj (w i) (w j) == LAdj i j)

def row63Certs (r : Fin 5) : List (List (Fin 18)) :=
  match r.val with
  | 0 => [[0, 1, 2, 3, 4], [0, 4, 3, 2]]
  | 1 => [[0, 1, 2, 3, 4], [0, 1, 10, 3], [0, 4, 3, 2]]
  | 2 => [[0, 4, 10, 2], [0, 1, 2, 3, 4], [1, 13, 4, 3], [0, 1, 2, 3], [0, 8, 2, 5], [8, 0, 6, 3]]
  | 3 => [[0, 14, 10, 2], [1, 12, 11, 4], [0, 1, 2, 3, 4], [0, 13, 2, 3], [8, 0, 6, 3],
          [1, 0, 4, 3], [0, 8, 2, 5], [2, 1, 0, 4], [1, 9, 3, 6]]
  | _ => [[0, 1, 2, 3, 4], [0, 1, 10, 3], [1, 0, 11, 3], [0, 12, 3, 2], [2, 14, 0, 4],
          [0, 8, 2, 5], [0, 13, 2, 3], [2, 9, 0, 7], [0, 4, 10, 2], [8, 0, 6, 3], [1, 2, 3, 4]]

def certToWitness (adj : Fin 18 → Fin 18 → Bool) (c : List (Fin 18)) : Option (Fin 6 → Fin 18) :=
  match c with
  | [a, b, c0, d] =>
    let w : Fin 6 → Fin 18 := ![15, a, b, c0, d, 16]
    if isInducedL18 adj w then some w else none
  | [v0, v1, v2, v3, v4] =>
    let rots : List (Fin 6 → Fin 18) :=
      [![v0, v1, v2, v3, v4, 15], ![v1, v2, v3, v4, v0, 15], ![v2, v3, v4, v0, v1, 15],
       ![v3, v4, v0, v1, v2, 15], ![v4, v0, v1, v2, v3, 15]]
    rots.find? (isInducedL18 adj)
  | _ => none

def row63Witness (r : Fin 5) (mask : Fin 32) : Fin 6 → Fin 18 :=
  match (row63Certs r).findSome? (certToWitness (row63Adj r mask)) with
  | some w => w
  | none => fun _ => 0

def outsideAdjJ (c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool) (p q : Fin 11) : Bool :=
  if p == q then false
  else if p.val == 10 || q.val == 10 then
    let w := if p.val == 10 then q.val else p.val
    w < 5
  else
    let a := min p.val q.val
    let b := max p.val q.val
    let ra : Fin 5 := ⟨a % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩
    let rb : Fin 5 := ⟨b % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩
    if ra == rb then
      match ra.val with
      | 0 => v0
      | 1 => v1
      | 2 => v2
      | 3 => v3
      | _ => v4
    else if pentAdj ra rb then true
    else if a < 5 && b < 5 then
      match a, b with
      | 0, 2 => c02
      | 0, 3 => c03
      | 1, 3 => c13
      | 1, 4 => c14
      | 2, 4 => c24
      | _, _ => false
    else false

def outsideAdjG (c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool) (p q : Fin 11) : Bool :=
  (p != q) && !outsideAdjJ c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 p q

def constC (lam : ℕ) : ℕ := 8 * (lam + 24)
def constO (lam : ℕ) : ℕ := 200 * (lam + 20000)
def constTstar (lam : ℕ) : ℕ := max (constC lam) (max (constO lam) 60)
def constD (lam : ℕ) : ℕ := 256 * (64 + 16 ^ 10 * (constTstar lam + 12))
def constA0 (lam : ℕ) : ℕ := 128 * (constC lam) ^ 2
def constRstar (lam : ℕ) : ℕ := 8 * constD lam
def constLstar (lam : ℕ) : ℕ := 1024 * (constRstar lam) ^ 2
def constB (lam : ℕ) : ℕ := lam + 100 * (constA0 lam + constLstar lam + 1)
def constDstar (lam : ℕ) : ℕ := 4 * constB lam
def constE (lam : ℕ) : ℕ := (4 * constDstar lam + 8) * (3 * constDstar lam + 10)
def constM (lam : ℕ) : ℕ := 100 * (constC lam + constA0 lam + 1)
def constA (lam : ℕ) : ℕ := 10 * (constM lam + 1) * (8 * constE lam + 100 * constA0 lam + 100)

/-! ### Flagship Theorems (20 Declarations — Pure Term-Mode Forwarding) -/

theorem LAdj_edge_count :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2 ∧ LAdj p.1 p.2 = true)).card = 6 :=
  EhC5Leaf.LAdj_edge_count

theorem LAdj_degree (i : Fin 6) :
    ((Finset.univ : Finset (Fin 6)).filter (fun j => LAdj i j = true)).card =
      if i = 0 then 3 else if i = 5 then 1 else 2 :=
  EhC5Leaf.LAdj_degree i

theorem isInducedL_of_pairs {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v)
    (h_symm : ∀ u v, adj u v → adj v u)
    {f : Fin 6 → V}
    (h_inj : Function.Injective f)
    (e01 : adj (f 0) (f 1)) (e12 : adj (f 1) (f 2)) (e23 : adj (f 2) (f 3))
    (e34 : adj (f 3) (f 4)) (e04 : adj (f 0) (f 4)) (e05 : adj (f 0) (f 5))
    (n02 : ¬ adj (f 0) (f 2)) (n03 : ¬ adj (f 0) (f 3)) (n13 : ¬ adj (f 1) (f 3))
    (n14 : ¬ adj (f 1) (f 4)) (n15 : ¬ adj (f 1) (f 5)) (n24 : ¬ adj (f 2) (f 4))
    (n25 : ¬ adj (f 2) (f 5)) (n35 : ¬ adj (f 3) (f 5)) (n45 : ¬ adj (f 4) (f 5)) :
    IsInducedL adj f :=
  EhC5Leaf.isInducedL_of_pairs h_irrefl h_symm h_inj
    e01 e12 e23 e34 e04 e05 n02 n03 n13 n14 n15 n24 n25 n35 n45

theorem constraint1_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {v0 v1 v2 v3 v4 x : V}
    (h_inj : Function.Injective ![v0, v1, v2, v3, v4, x])
    (h01 : adj v0 v1) (h12 : adj v1 v2) (h23 : adj v2 v3) (h34 : adj v3 v4) (h04 : adj v0 v4)
    (n02 : ¬ adj v0 v2) (n03 : ¬ adj v0 v3) (n13 : ¬ adj v1 v3) (n14 : ¬ adj v1 v4) (n24 : ¬ adj v2 v4)
    (hx0 : adj v0 x) (nx1 : ¬ adj v1 x) (nx2 : ¬ adj v2 x) (nx3 : ¬ adj v3 x) (nx4 : ¬ adj v4 x) :
    IsInducedL adj ![v0, v1, v2, v3, v4, x] :=
  EhC5Leaf.constraint1_forces_L h_irrefl h_symm h_inj
    h01 h12 h23 h34 h04 n02 n03 n13 n14 n24 hx0 nx1 nx2 nx3 nx4

theorem constraint2_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {a b c d x e : V}
    (h_inj : Function.Injective ![x, a, b, c, d, e])
    (hab : adj a b) (hbc : adj b c) (hcd : adj c d)
    (nac : ¬ adj a c) (nad : ¬ adj a d) (nbd : ¬ adj b d)
    (hxa : adj x a) (nxb : ¬ adj x b) (nxc : ¬ adj x c) (hxd : adj x d)
    (hxe : adj x e) (nae : ¬ adj a e) (nbe : ¬ adj b e) (nce : ¬ adj c e) (nde : ¬ adj d e) :
    IsInducedL adj ![x, a, b, c, d, e] :=
  EhC5Leaf.constraint2_forces_L h_irrefl h_symm h_inj
    hab hbc hcd nac nad nbd hxa nxb nxc hxd hxe nae nbe nce nde

theorem constraint3_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {a b x y e r : V}
    (h_inj : Function.Injective ![e, x, a, b, y, r])
    (hab : adj a b) (nxy : ¬ adj x y)
    (hxa : adj x a) (hyb : adj y b) (nxb : ¬ adj x b) (nya : ¬ adj y a)
    (hex : adj e x) (hey : adj e y) (nea : ¬ adj e a) (neb : ¬ adj e b)
    (her : adj e r) (nxr : ¬ adj x r) (nar : ¬ adj a r) (nbr : ¬ adj b r) (nyr : ¬ adj y r) :
    IsInducedL adj ![e, x, a, b, y, r] :=
  EhC5Leaf.constraint3_forces_L h_irrefl h_symm h_inj
    hab nxy hxa hyb nxb nya hex hey nea neb her nxr nar nbr nyr

theorem matching_identity_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {a1 a2 b1 b2 q e : V}
    (h_inj : Function.Injective ![q, b1, a1, a2, b2, e])
    (ha : adj a1 a2) (nb : ¬ adj b1 b2)
    (hm1 : adj b1 a1) (hm2 : adj a2 b2) (nc1 : ¬ adj b1 a2) (nc2 : ¬ adj a1 b2)
    (hqb1 : adj q b1) (hqb2 : adj q b2) (nqa1 : ¬ adj q a1) (nqa2 : ¬ adj q a2)
    (hqe : adj q e) (nb1e : ¬ adj b1 e) (na1e : ¬ adj a1 e) (na2e : ¬ adj a2 e) (nb2e : ¬ adj b2 e) :
    IsInducedL adj ![q, b1, a1, a2, b2, e] :=
  EhC5Leaf.matching_identity_forces_L h_irrefl h_symm h_inj
    ha nb hm1 hm2 nc1 nc2 hqb1 hqb2 nqa1 nqa2 hqe nb1e na1e na2e nb2e

theorem ordered_T_diag1_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {b1 b2 b3 b4 a p : V}
    (h_inj : Function.Injective ![a, b1, b3, b4, b2, p])
    (h13 : adj b1 b3) (h34 : adj b3 b4) (h24 : adj b2 b4)
    (n12 : ¬ adj b1 b2) (n14 : ¬ adj b1 b4) (n23 : ¬ adj b2 b3)
    (ha1 : adj a b1) (ha2 : adj a b2) (na3 : ¬ adj a b3) (na4 : ¬ adj a b4)
    (hap : adj a p) (n1p : ¬ adj b1 p) (n2p : ¬ adj b2 p) (n3p : ¬ adj b3 p) (n4p : ¬ adj b4 p) :
    IsInducedL adj ![a, b1, b3, b4, b2, p] :=
  EhC5Leaf.ordered_T_diag1_forces_L h_irrefl h_symm h_inj
    h13 h34 h24 n12 n14 n23 ha1 ha2 na3 na4 hap n1p n2p n3p n4p

theorem row3_two_label_clique_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {u0i u1i u3i u1j x y : V}
    (h_inj : Function.Injective ![u1j, y, x, u1i, u0i, u3i])
    (h1jy : adj u1j y) (hyx : adj y x) (hx1i : adj x u1i)
    (h1i0i : adj u1i u0i) (h1j0i : adj u1j u0i) (h1j3i : adj u1j u3i)
    (n1jx : ¬ adj u1j x) (n1j1i : ¬ adj u1j u1i) (ny1i : ¬ adj y u1i)
    (ny0i : ¬ adj y u0i) (ny3i : ¬ adj y u3i) (nx0i : ¬ adj x u0i)
    (nx3i : ¬ adj x u3i) (n1i3i : ¬ adj u1i u3i) (n0i3i : ¬ adj u0i u3i) :
    IsInducedL adj ![u1j, y, x, u1i, u0i, u3i] :=
  EhC5Leaf.row3_two_label_clique_forces_L h_irrefl h_symm h_inj
    h1jy hyx hx1i h1i0i h1j0i h1j3i
    n1jx n1j1i ny1i ny0i ny3i nx0i nx3i n1i3i n0i3i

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
    ¬ adj r4 y :=
  EhC5Leaf.row2_outside_role4_cannot_see_y h_irrefl h_symm h_free h_inj_c1 h_inj_c2
    h01 h12 h23 h34 h04 n02 n03 n13 n14 n24 ny0 ny2 ny3 hye n1e n2e n3e n4e

theorem row2_three_label_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {u0k u2j y x u2i u4 : V}
    (h_inj : Function.Injective ![u0k, u2j, y, x, u2i, u4])
    (h0k2j : adj u0k u2j) (h2jy : adj u2j y) (hyx : adj y x)
    (hx2i : adj x u2i) (h0k2i : adj u0k u2i) (h0k4 : adj u0k u4)
    (n0ky : ¬ adj u0k y) (n0kx : ¬ adj u0k x) (n2jx : ¬ adj u2j x)
    (n2j2i : ¬ adj u2j u2i) (n2j4 : ¬ adj u2j u4) (ny2i : ¬ adj y u2i)
    (ny4 : ¬ adj y u4) (nx4 : ¬ adj x u4) (n2i4 : ¬ adj u2i u4) :
    IsInducedL adj ![u0k, u2j, y, x, u2i, u4] :=
  EhC5Leaf.row2_three_label_forces_L h_irrefl h_symm h_inj
    h0k2j h2jy hyx hx2i h0k2i h0k4
    n0ky n0kx n2jx n2j2i n2j4 ny2i ny4 nx4 n2i4

theorem full_cycle_reverse_arc_forces_L {V : Type*} {adj : V → V → Prop}
    (h_irrefl : ∀ v, ¬ adj v v) (h_symm : ∀ u v, adj u v → adj v u)
    {u00 u21 u02 u20 x e : V}
    (h_inj : Function.Injective ![x, u00, u21, u02, u20, e])
    (h00_21 : adj u00 u21) (h21_02 : adj u21 u02) (h02_20 : adj u02 u20)
    (n00_02 : ¬ adj u00 u02) (n00_20 : ¬ adj u00 u20) (n21_20 : ¬ adj u21 u20)
    (hx00 : adj x u00) (nx21 : ¬ adj x u21) (nx02 : ¬ adj x u02) (hx20 : adj x u20)
    (hxe : adj x e) (n00e : ¬ adj u00 e) (n21e : ¬ adj u21 e) (n02e : ¬ adj u02 e) (n20e : ¬ adj u20 e) :
    IsInducedL adj ![x, u00, u21, u02, u20, e] :=
  EhC5Leaf.full_cycle_reverse_arc_forces_L h_irrefl h_symm h_inj
    h00_21 h21_02 h02_20 n00_02 n00_20 n21_20 hx00 nx21 nx02 hx20 hxe n00e n21e n02e n20e

theorem section63_table_all_rows_certified (r : Fin 5) (mask : Fin 32)
    (hSupp : row63SupportedNonempty r mask = true)
    (hNe : mask.val ≠ row63Survivor r) :
    IsInducedL (fun u v => row63Adj r mask u v = true) (row63Witness r mask) :=
  EhC5Leaf.section63_table_all_rows_certified r mask hSupp hNe

theorem section9_outside_all_1024_completions
    (c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool) :
    HasInducedL (fun u v => outsideAdjG c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 u v = true) :=
  EhC5Leaf.section9_outside_all_1024_completions c02 c03 c13 c14 c24 v0 v1 v2 v3 v4

theorem section32_uniform_blockade_rpow {l b n : ℝ} (hl : 1 ≤ l) (hb : 0 < b) (hn : 0 < n) :
    n ^ (1 / (100 * b)) ≤ l * (l ^ (-4 * b) * n) ^ (1 / (100 * b)) :=
  EhC5Leaf.section32_uniform_blockade_rpow hl hb hn

theorem section33_record_bound_margin {r : ℕ} (hr : 2 ≤ r) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ (2 : ℝ) ^ (-16 : ℤ)) :
    40 * (r : ℝ) ^ 2 * p ^ (-2 : ℤ) ≤ p ^ (-(16 * (r : ℤ))) / 4 :=
  EhC5Leaf.section33_record_bound_margin hr hp0 hp

theorem section33_six_vertex_margin {r : ℕ} (hr : 2 ≤ r) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ (2 : ℝ) ^ (-16 : ℤ)) :
    (2 * p ^ (-(16 * (r : ℤ) ^ 2))) ^ 6 * p ^ (128 * (r : ℤ) ^ 2) < 1 / 4 :=
  EhC5Leaf.section33_six_vertex_margin hr hp0 hp

theorem section65_poly_bounds {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) :
    let U := n + h + 2
    (n + 1) * (64 * n * h + 1) * h * (h + 1) ≤ U ^ 10 ∧
    12 * (4 * h + 2) * n * h ^ 2 ≤ U ^ 8 ∧
    25 ≤ U ^ 3 :=
  EhC5Leaf.section65_poly_bounds hn hh

theorem section8_comb_width_bound {z k W : ℝ}
    (hz0 : 0 < z) (hz : z ≤ (2 : ℝ) ^ (-24 : ℤ))
    (hk : z ^ (-2 : ℤ) ≤ k) (hW : 0 < W) :
    k ^ (-1 / 2 : ℝ) ≤ z ∧ W / k ^ 11 ≤ z ^ 16 * W / (2 * k ^ 2) :=
  EhC5Leaf.section8_comb_width_bound hz0 hz hk hW

theorem constant_chain_all_inequalities (lam : ℕ) (hlam : 1 ≤ lam) :
    let C := constC lam
    let a0 := constA0 lam
    let Ls := constLstar lam
    let B := constB lam
    let Ds := constDstar lam
    let E := constE lam
    let M := constM lam
    let A := constA lam
    96 * (C - 4) > 2 * lam ∧ 8 < C ∧
    B ≥ 16 * a0 + 1 ∧
    B ≥ 2 * Ls + 12 ∧
    4 * B ≥ B + 2 * Ls + 20 ∧
    4 * B ≥ B + 16 * a0 + 3 ∧
    Ds + 2 * B * (4 * Ds + 7) + 2 < E ∧
    Ds * (4 * Ds + 8) ≤ E ∧
    2 * Ds ≤ E ∧
    M > 16 * a0 + 8 ∧
    M - 1 > 17 * C ∧
    A ≥ 8 * E * (M + 1) + 1 ∧
    A ≥ 16 * a0 + (M + 1) * (8 * E + 1) + 3 ∧
    A ≥ 16 * a0 + 8 * E * (M + 1) + 2 :=
  EhC5Leaf.constant_chain_all_inequalities lam hlam

end PalomarEhC5Leaf
