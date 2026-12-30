module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases

/-!
# Core Definitions for `L = C_5 + pendant edge`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Defines the six-vertex target graph `L = C_5 + leaf` with vertices `0, 1, 2, 3, 4, 5` and edges
`01, 12, 23, 34, 40, 05`, together with the induced-embedding predicate `IsInducedL`,
`HasInducedL`, `LFree`, basic invariants (symmetry, irreflexivity, edge count `6`, degree
sequence `[3, 2, 2, 2, 2, 1]`), and the 15-pair characterization lemma `isInducedL_of_pairs`.
-/

@[expose] public section

namespace EhC5Leaf

/-- Explicit adjacency matrix of `L = C_5 + leaf` on `Fin 6` (edges `01,12,23,34,40,05`). -/
def LAdj (i j : Fin 6) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 3, 4 | 4, 3 => true
  | 4, 0 | 0, 4 => true
  | 0, 5 | 5, 0 => true
  | _, _ => false

/-- An injective map `f : Fin 6 → V` is an induced embedding of `L` in `(V, adj)`. -/
def IsInducedL {V : Type*} (adj : V → V → Prop) (f : Fin 6 → V) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin 6, adj (f i) (f j) ↔ LAdj i j = true

/-- Existence of an induced copy of `L` in `(V, adj)`. -/
def HasInducedL {V : Type*} (adj : V → V → Prop) : Prop :=
  ∃ f : Fin 6 → V, IsInducedL adj f

/-- A graph `(V, adj)` is `L`-free when it contains no induced copy of `L`. -/
def LFree {V : Type*} (adj : V → V → Prop) : Prop :=
  ¬ HasInducedL adj

/-- Pentagon adjacency modulo `5` on `Fin 5`. -/
def pentAdj (u v : Fin 5) : Bool :=
  let d := (u.val + 5 - v.val) % 5
  d == 1 || d == 4

theorem LAdj_irrefl (i : Fin 6) : LAdj i i = false := by
  fin_cases i <;> rfl

theorem LAdj_symm (i j : Fin 6) : LAdj i j = LAdj j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem LAdj_edge_count :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2 ∧ LAdj p.1 p.2 = true)).card = 6 := by
  decide

theorem LAdj_degree (i : Fin 6) :
    ((Finset.univ : Finset (Fin 6)).filter (fun j => LAdj i j = true)).card =
      if i = 0 then 3 else if i = 5 then 1 else 2 := by
  fin_cases i <;> decide

/-- Exact 15-pair characterization of `IsInducedL` for any simple (irreflexive, symmetric) graph. -/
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
    IsInducedL adj f := by
  refine ⟨h_inj, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [LAdj]
  all_goals first
    | exact h_irrefl _
    | exact e01 | exact h_symm _ _ e01
    | exact e12 | exact h_symm _ _ e12
    | exact e23 | exact h_symm _ _ e23
    | exact e34 | exact h_symm _ _ e34
    | exact e04 | exact h_symm _ _ e04
    | exact e05 | exact h_symm _ _ e05
    | exact n02 | exact fun h => n02 (h_symm _ _ h)
    | exact n03 | exact fun h => n03 (h_symm _ _ h)
    | exact n13 | exact fun h => n13 (h_symm _ _ h)
    | exact n14 | exact fun h => n14 (h_symm _ _ h)
    | exact n15 | exact fun h => n15 (h_symm _ _ h)
    | exact n24 | exact fun h => n24 (h_symm _ _ h)
    | exact n25 | exact fun h => n25 (h_symm _ _ h)
    | exact n35 | exact fun h => n35 (h_symm _ _ h)
    | exact n45 | exact fun h => n45 (h_symm _ _ h)

/-- Helper to build `Function.Injective` for a 6-tuple of distinct vertices. -/
theorem fin6_injective_of_ne {V : Type*} {v0 v1 v2 v3 v4 v5 : V}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5)
    (h45 : v4 ≠ v5) :
    Function.Injective ![v0, v1, v2, v3, v4, v5] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals first
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h04 | exact absurd hij.symm h04
    | exact absurd hij h05 | exact absurd hij.symm h05
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h14 | exact absurd hij.symm h14
    | exact absurd hij h15 | exact absurd hij.symm h15
    | exact absurd hij h23 | exact absurd hij.symm h23
    | exact absurd hij h24 | exact absurd hij.symm h24
    | exact absurd hij h25 | exact absurd hij.symm h25
    | exact absurd hij h34 | exact absurd hij.symm h34
    | exact absurd hij h35 | exact absurd hij.symm h35
    | exact absurd hij h45 | exact absurd hij.symm h45

end EhC5Leaf
