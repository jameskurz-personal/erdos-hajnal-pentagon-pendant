module

public import EhC5Leaf.CoreDefs

/-!
# Pillar 2: Exhaustive Finite Certificates for §6.3 (Table of 5 Orbits) & §9 (All 1024 Outside Completions)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Certifies inside the Lean 4 kernel (using zero `native_decide` and strictly standard axioms):

1. **§6.3 Local Lemma Table (`section63_table_all_rows_certified`)**: for each of the 5 dihedral
   orbits of connected discrepancy sets `Δ[D]`, every nonempty support mask `m` supported on `D`
   other than the unique listed survivor (`none`, `{2,3}`, `{1,2}`, `none`, `{0,1,2,3,4}`) admits
   an explicit induced copy of `L = C_5 + leaf` in the 3-label configuration.
2. **§9 Outside-Vertex 1024-Completion Theorem (`section9_outside_all_1024_completions`)**: for
   every one of the `2^10 = 1024` boolean assignments to the 5 chord bits and 5 vertical bits on
   the 11-vertex outside-vertex configuration, the host graph `G = J̄` contains an induced copy of
   `L = C_5 + leaf`. Proved cleanly by dihedral rotation symmetry reducing to the no-chord row and
   the four chord-`02` rows.
-/

@[expose] public section

namespace EhC5Leaf

/-! ### Part 1: §6.3 Discrepancy Table (5 Canonical Dihedral Orbits) -/

/-- Whether unordered pair `{u, v}` lies in the canonical discrepancy edge set `Δ[D]` of row `r`. -/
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

/-- Vertex set `D` of the connected component `Δ[D]` for row `r`. -/
def row63InD (r : Fin 5) (u : Fin 5) : Bool :=
  match r.val with
  | 0 => u.val == 0 || u.val == 2
  | 1 => u.val == 0 || u.val == 2 || u.val == 3
  | 2 => u.val == 0 || u.val == 1 || u.val == 2 || u.val == 3
  | _ => true

/-- Unique surviving support bitmask in row `r` (`0` means no nonempty survivor). -/
def row63Survivor (r : Fin 5) : Nat :=
  match r.val with
  | 0 => 0
  | 1 => 12 -- {2, 3}
  | 2 => 6  -- {1, 2}
  | 3 => 0
  | _ => 31 -- {0, 1, 2, 3, 4}

/-- Whether `mask` is a nonempty subset of `D` for row `r`. -/
def row63SupportedNonempty (r : Fin 5) (mask : Fin 32) : Bool :=
  mask.val != 0 &&
    ((List.finRange 5).all fun u => !((mask.val >>> u.val) &&& 1 == 1) || row63InD r u)

/-- Exact 18-vertex configuration graph of §6.3:
`0..14` encode `(label i, role u)` as `5*i + u` (for `u ∉ D`, only `i = 0` is used),
`15` is pin `x`, `16` is root `e`, and `17` is root `r`. -/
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

/-- Check if a 6-tuple of vertices in `Fin 18` is an induced copy of `L` in `row63Adj r mask`. -/
def isInducedL18 (adj : Fin 18 → Fin 18 → Bool) (w : Fin 6 → Fin 18) : Bool :=
  (List.finRange 6).all fun i =>
    (List.finRange 6).all fun j =>
      ((i == j) == (w i == w j)) && (adj (w i) (w j) == LAdj i j)

theorem isInducedL_of_isInducedL18 {adj : Fin 18 → Fin 18 → Bool} {w : Fin 6 → Fin 18}
    (h : isInducedL18 adj w = true) :
    IsInducedL (fun u v => adj u v = true) w := by
  have hall : ∀ i j : Fin 6, ((i == j) == (w i == w j)) = true ∧ adj (w i) (w j) = LAdj i j := by
    intro i j
    have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    simpa [Bool.and_eq_true, beq_iff_eq] using h2
  refine ⟨?_, ?_⟩
  · intro i j hij
    have h1 := (hall i j).1
    simp [hij] at h1
    exact h1
  · intro i j
    dsimp only
    rw [(hall i j).2]

/-- Candidate certificate list for row `r` from §6.3: each entry is either a 5-vertex pentagon
(producing an embedding with pin `x = 15` attached to its unique hit vertex) or a 4-vertex path
(producing an embedding with pin `x = 15` seeing both ends and root `e = 16` as leaf). -/
def row63Certs (r : Fin 5) : List (List (Fin 18)) :=
  match r.val with
  | 0 => [[0, 1, 2, 3, 4], [0, 4, 3, 2]]
  | 1 => [[0, 1, 2, 3, 4], [0, 1, 10, 3], [0, 4, 3, 2]]
  | 2 => [[0, 4, 10, 2], [0, 1, 2, 3, 4], [1, 13, 4, 3], [0, 1, 2, 3], [0, 8, 2, 5], [8, 0, 6, 3]]
  | 3 => [[0, 14, 10, 2], [1, 12, 11, 4], [0, 1, 2, 3, 4], [0, 13, 2, 3], [8, 0, 6, 3],
          [1, 0, 4, 3], [0, 8, 2, 5], [2, 1, 0, 4], [1, 9, 3, 6]]
  | _ => [[0, 1, 2, 3, 4], [0, 1, 10, 3], [1, 0, 11, 3], [0, 12, 3, 2], [2, 14, 0, 4],
          [0, 8, 2, 5], [0, 13, 2, 3], [2, 9, 0, 7], [0, 4, 10, 2], [8, 0, 6, 3], [1, 2, 3, 4]]

/-- Convert a matched §6.3 certificate (pentagon with 1 hit or path with end hits) into a `Fin 6 → Fin 18`. -/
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

/-- Explicit witness selector for row `r` and support `mask`. -/
def row63Witness (r : Fin 5) (mask : Fin 32) : Fin 6 → Fin 18 :=
  match (row63Certs r).findSome? (certToWitness (row63Adj r mask)) with
  | some w => w
  | none => fun _ => 0

theorem section63_table_check_bool :
    ((List.finRange 5).all fun r =>
      (List.finRange 32).all fun mask =>
        !(row63SupportedNonempty r mask && (mask.val != row63Survivor r)) ||
          isInducedL18 (row63Adj r mask) (row63Witness r mask)) = true := by
  decide

/-- **§6.3 Local Lemma Table (all 5 dihedral orbits):** for every row `r : Fin 5` and every
nonempty support mask `mask : Fin 32` supported on `D` other than `row63Survivor r`, the
3-label configuration graph contains an explicit induced copy of `L = C_5 + leaf`. -/
theorem section63_table_all_rows_certified (r : Fin 5) (mask : Fin 32)
    (hSupp : row63SupportedNonempty r mask = true)
    (hNe : mask.val ≠ row63Survivor r) :
    IsInducedL (fun u v => row63Adj r mask u v = true) (row63Witness r mask) := by
  have h1 := List.all_eq_true.mp section63_table_check_bool r (List.mem_finRange r)
  have h2 := List.all_eq_true.mp h1 mask (List.mem_finRange mask)
  have hne_b : (mask.val != row63Survivor r) = true := bne_iff_ne.mpr hNe
  simp [hSupp, hne_b] at h2
  exact isInducedL_of_isInducedL18 h2

/-! ### Part 2: §9 Outside-Vertex 1024-Completion Theorem -/

/-- Exact adjacency in `J` on the 11-vertex outside-vertex configuration (`x_0..x_4` = `0..4`,
`y_0..y_4` = `5..9`, outside vertex `v` = `10`), parameterized by the 5 chord bits among `x_0..x_4`
and the 5 vertical bits `(x_i, y_i)`. -/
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

/-- Complementary adjacency in the host graph `G = J̄` on the 11-vertex configuration. -/
def outsideAdjG (c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool) (p q : Fin 11) : Bool :=
  (p != q) && !outsideAdjJ c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 p q

theorem outsideAdjG_irrefl (c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool) (p : Fin 11) :
    ¬ (outsideAdjG c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 p p = true) := by
  simp [outsideAdjG]

theorem outsideAdjJ_symm (c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool) (p q : Fin 11) :
    outsideAdjJ c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 p q =
    outsideAdjJ c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 q p := by
  unfold outsideAdjJ
  by_cases hpq : p = q
  · subst hpq; rfl
  · have h1 : (p == q) = false := beq_false_of_ne hpq
    have h2 : (q == p) = false := beq_false_of_ne (Ne.symm hpq)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.or_comm, min_comm, max_comm]
    by_cases h10 : p.val = 10 ∨ q.val = 10
    · rcases h10 with hp | hq
      · have hqne : q.val ≠ 10 := fun h => hpq (Fin.ext (hp.trans h.symm))
        simp [hp, hqne]
      · have hpne : p.val ≠ 10 := fun h => hpq (Fin.ext (h.trans hq.symm))
        simp [hq, hpne]
    · rw [not_or] at h10
      simp [h10.1, h10.2]

theorem outsideAdjG_symm (c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool) (p q : Fin 11) :
    outsideAdjG c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 p q = true →
    outsideAdjG c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 q p = true := by
  simp only [outsideAdjG, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
  intro ⟨hne, hJ⟩
  exact ⟨hne.symm, by rw [outsideAdjJ_symm]; exact hJ⟩

/-- Row 1 of the §9 outside table (no chord): cycle `9-1-3-0-2-9`, leaf `10` at `9`. -/
theorem section9_row1_no_chord (v0 v1 v2 v3 v4 : Bool) :
    IsInducedL (fun u v => outsideAdjG false false false false false v0 v1 v2 v3 v4 u v = true)
      ![9, 1, 3, 0, 2, 10] := by
  refine isInducedL_of_pairs
    (outsideAdjG_irrefl _ _ _ _ _ _ _ _ _ _)
    (outsideAdjG_symm _ _ _ _ _ _ _ _ _ _)
    (fin6_injective_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [outsideAdjG, outsideAdjJ, pentAdj]

/-- Row 2 of the §9 outside table (chord `02` and `J`-edge `05`, i.e., `v0 = true`):
edges in `G` on `012589` are `08, 18, 19, 25, 29, 58`; cycle `8-5-2-9-1-8`, leaf `0` at `8`. -/
theorem section9_row2_chord02_v0 (c03 c13 c14 c24 v1 v2 v3 v4 : Bool) :
    IsInducedL (fun u v => outsideAdjG true c03 c13 c14 c24 true v1 v2 v3 v4 u v = true)
      ![8, 5, 2, 9, 1, 0] := by
  refine isInducedL_of_pairs
    (outsideAdjG_irrefl _ _ _ _ _ _ _ _ _ _)
    (outsideAdjG_symm _ _ _ _ _ _ _ _ _ _)
    (fin6_injective_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [outsideAdjG, outsideAdjJ, pentAdj]

/-- Row 3 of the §9 outside table (chord `02`, `v0 = false`, `v2 = true`):
edges in `G` on `012789` are `07, 08, 18, 19, 29, 79`; cycle `9-7-0-8-1-9`, leaf `2` at `9`. -/
theorem section9_row3_chord02_v2 (c03 c13 c14 c24 v1 v3 v4 : Bool) :
    IsInducedL (fun u v => outsideAdjG true c03 c13 c14 c24 false v1 true v3 v4 u v = true)
      ![9, 7, 0, 8, 1, 2] := by
  refine isInducedL_of_pairs
    (outsideAdjG_irrefl _ _ _ _ _ _ _ _ _ _)
    (outsideAdjG_symm _ _ _ _ _ _ _ _ _ _)
    (fin6_injective_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [outsideAdjG, outsideAdjJ, pentAdj]

/-- Row 4 of the §9 outside table (chord `02`, `v0 = false`, `v2 = false`, `c03 = false`):
edges in `G` on `02367a` are `03, 07, 27, 36, 6a, 7a`; cycle `7-0-3-6-10-7`, leaf `2` at `7`. -/
theorem section9_row4_chord02_no03 (c13 c14 c24 v1 v3 v4 : Bool) :
    IsInducedL (fun u v => outsideAdjG true false c13 c14 c24 false v1 false v3 v4 u v = true)
      ![7, 0, 3, 6, 10, 2] := by
  refine isInducedL_of_pairs
    (outsideAdjG_irrefl _ _ _ _ _ _ _ _ _ _)
    (outsideAdjG_symm _ _ _ _ _ _ _ _ _ _)
    (fin6_injective_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [outsideAdjG, outsideAdjJ, pentAdj]

/-- Row 5 of the §9 outside table (chord `02`, `v0 = false`, `v2 = false`, `c03 = true`):
edges in `G` on `023569` are `05, 25, 29, 35, 36, 69`; cycle `5-2-9-6-3-5`, leaf `0` at `5`. -/
theorem section9_row5_chord02_c03 (c13 c14 c24 v1 v3 v4 : Bool) :
    IsInducedL (fun u v => outsideAdjG true true c13 c14 c24 false v1 false v3 v4 u v = true)
      ![5, 2, 9, 6, 3, 0] := by
  refine isInducedL_of_pairs
    (outsideAdjG_irrefl _ _ _ _ _ _ _ _ _ _)
    (outsideAdjG_symm _ _ _ _ _ _ _ _ _ _)
    (fin6_injective_of_ne (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [outsideAdjG, outsideAdjJ, pentAdj]

/-- Combining Rows 2–5: whenever chord `02` is present, `G` contains an induced `L` for all
512 settings of the remaining 9 uncontrolled bits. -/
theorem section9_outside_chord02 (c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool) :
    HasInducedL (fun u v => outsideAdjG true c03 c13 c14 c24 v0 v1 v2 v3 v4 u v = true) := by
  cases v0 with
  | true => exact ⟨_, section9_row2_chord02_v0 c03 c13 c14 c24 v1 v2 v3 v4⟩
  | false =>
    cases v2 with
    | true => exact ⟨_, section9_row3_chord02_v2 c03 c13 c14 c24 v1 v3 v4⟩
    | false =>
      cases c03 with
      | false => exact ⟨_, section9_row4_chord02_no03 c13 c14 c24 v1 v3 v4⟩
      | true => exact ⟨_, section9_row5_chord02_c03 c13 c14 c24 v1 v3 v4⟩

/-- Cyclic shift by `+1` modulo 5 on both 5-tuples `{0..4}` and `{5..9}`, fixing `10`. -/
def shift11 (p : Fin 11) : Fin 11 :=
  if h : p.val = 10 then 10
  else ⟨5 * (p.val / 5) + (p.val % 5 + 1) % 5, by omega⟩

theorem shift11_injective : Function.Injective shift11 := by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp [shift11] at h ⊢

/-- Cyclic shift by `+1` permutes the 5 chord bits `(c02,c03,c13,c14,c24) ↦ (c13,c14,c24,c02,c03)`
and vertical bits `(v0,v1,v2,v3,v4) ↦ (v1,v2,v3,v4,v0)` while preserving `outsideAdjG`. -/
theorem outsideAdjG_shift11 (c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool) (p q : Fin 11) :
    outsideAdjG c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 (shift11 p) (shift11 q) =
    outsideAdjG c13 c14 c24 c02 c03 v1 v2 v3 v4 v0 p q := by
  fin_cases p <;> fin_cases q <;> simp [outsideAdjG, outsideAdjJ, shift11, pentAdj]

theorem hasInducedL_of_shift11 {c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool}
    (h : HasInducedL (fun u v => outsideAdjG c13 c14 c24 c02 c03 v1 v2 v3 v4 v0 u v = true)) :
    HasInducedL (fun u v => outsideAdjG c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 u v = true) := by
  rcases h with ⟨f, h_inj, h_adj⟩
  refine ⟨shift11 ∘ f, shift11_injective.comp h_inj, ?_⟩
  intro i j
  simp only [Function.comp_apply, outsideAdjG_shift11]
  exact h_adj i j

/-- **§9 Outside-Vertex 1024-Completion Theorem:** for EVERY one of the `2^10 = 1024` boolean
assignments to the 5 chord bits and 5 vertical bits, the host graph `G = J̄` contains an induced
copy of `L = C_5 + leaf`. -/
theorem section9_outside_all_1024_completions
    (c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 : Bool) :
    HasInducedL (fun u v => outsideAdjG c02 c03 c13 c14 c24 v0 v1 v2 v3 v4 u v = true) := by
  cases c02 with
  | true => exact section9_outside_chord02 c03 c13 c14 c24 v0 v1 v2 v3 v4
  | false =>
    cases c13 with
    | true => exact hasInducedL_of_shift11 (section9_outside_chord02 c14 c24 false c03 v1 v2 v3 v4 v0)
    | false =>
      cases c24 with
      | true =>
        exact hasInducedL_of_shift11 (hasInducedL_of_shift11
          (section9_outside_chord02 false c03 false c14 v2 v3 v4 v0 v1))
      | false =>
        cases c03 with
        | true =>
          exact hasInducedL_of_shift11 (hasInducedL_of_shift11 (hasInducedL_of_shift11
            (section9_outside_chord02 false c14 false false v3 v4 v0 v1 v2)))
        | false =>
          cases c14 with
          | true =>
            exact hasInducedL_of_shift11 (hasInducedL_of_shift11 (hasInducedL_of_shift11
              (hasInducedL_of_shift11 (section9_outside_chord02 false false false false v4 v0 v1 v2 v3))))
          | false =>
            exact ⟨_, section9_row1_no_chord v0 v1 v2 v3 v4⟩

end EhC5Leaf
