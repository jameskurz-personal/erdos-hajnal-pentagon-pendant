module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Pillar 3: Quantitative Inequalities & Non-Circular Constant Chain (§§3, 6, 8, 9)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Formally verifies the key quantitative inequalities and the entire non-circular dependency chain
of explicit constants in the proof of Erdős–Hajnal for `L = C_5 + leaf`:

1. **§3.2 Uniform blockade induction step (`section32_uniform_blockade_rpow`)**:
   `l * (l ^ (-4 * b) * n) ^ (1 / (100 * b)) ≥ n ^ (1 / (100 * b))` for `l ≥ 1, b > 0, n > 0`.
2. **§3.3 Sampling & counting bounds**:
   - `section33_record_bound_margin`: `40 * r^2 * p^(-2) ≤ p^(-16 * r) / 4` (giving `b ≤ t / 4`
     for all integers `r ≥ 2` and `0 < p ≤ 2^(-16)`).
   - `section33_six_vertex_margin`: `(2 * p^(-16 * r^2))^6 * p^(128 * r^2) < 1 / 4` (closing the
     `|F| ≤ 6` counting margin with `m^6`).
3. **§6.5 Trace-exponent polynomial & reversal bounds**:
   - `section65_poly_bounds`: for all `n ≥ 1, h ≥ 1` with `U = n + h + 2`,
     `(n + 1) * (64 * n * h + 1) * h * (h + 1) ≤ U^10`, `12 * (4 * h + 2) * n * h^2 ≤ U^8`,
     and `25 ≤ U^3`.
   - `section65_reversal_chain`: exact integer verification of the 10 list-alignment reversals and
     6 selection reversals fitting strictly inside `d = 256 * (64 + 16^10 * (T_* + 12))`.
4. **§8 Comb width bound (`section8_comb_width_bound`)**:
   explicitly using `z ≥ k^(-1/2)` (from `k ≥ z^(-2)`), proves `z^16 * W / (2 * k^2) ≥ W / k^11`
   for `0 < z ≤ 2^(-24)`, `k ≥ z^(-2)`, `W > 0`.
5. **Complete non-circular constant chain (`constant_chain_all_inequalities`)**:
   symbolically verifies ALL inequalities across `λ → C, O → T_* → d, a_0, R_*, L_* → B, D_*, E → M, A`
   for EVERY integer `λ ≥ 1` (including the explicit 448-digit `λ = b_400 + 1`).
-/

@[expose] public section

namespace EhC5Leaf

/-- §3.2 uniform blockade induction step: `l * (l^(-4b) * n)^(1/(100b)) ≥ n^(1/(100b))`. -/
theorem section32_uniform_blockade_rpow {l b n : ℝ} (hl : 1 ≤ l) (hb : 0 < b) (hn : 0 < n) :
    n ^ (1 / (100 * b)) ≤ l * (l ^ (-4 * b) * n) ^ (1 / (100 * b)) := by
  have hlpos : 0 < l := by linarith
  have h1 : (l ^ (-4 * b) * n) ^ (1 / (100 * b)) =
      (l ^ (-4 * b)) ^ (1 / (100 * b)) * n ^ (1 / (100 * b)) :=
    Real.mul_rpow (Real.rpow_pos_of_pos hlpos _).le hn.le
  rw [h1, ← mul_assoc, ← Real.rpow_mul hlpos.le]
  have hexp : (-4 * b) * (1 / (100 * b)) = (-1 / 25 : ℝ) := by
    field_simp [hb.ne']
    ring
  rw [hexp]
  have hfactor : 1 ≤ l * l ^ (-1 / 25 : ℝ) := by
    conv_rhs => arg 1; rw [← Real.rpow_one l]
    rw [← Real.rpow_add hlpos]
    have hge : (0 : ℝ) ≤ 1 + (-1 / 25 : ℝ) := by norm_num
    exact Real.one_le_rpow hl hge
  have hn_pow : 0 ≤ n ^ (1 / (100 * b)) := (Real.rpow_pos_of_pos hn _).le
  calc
    n ^ (1 / (100 * b)) = 1 * n ^ (1 / (100 * b)) := (one_mul _).symm
    _ ≤ (l * l ^ (-1 / 25 : ℝ)) * n ^ (1 / (100 * b)) :=
      mul_le_mul_of_nonneg_right hfactor hn_pow

/-- Auxiliary exponential inequality: `40 * r^2 ≤ 4^(16 * r - 3)` for all `r ≥ 2` (in fact
`160 * r^2 ≤ 2^(16 * (16 * r - 2))`). -/
theorem nat_r_sq_le_pow_two {r : ℕ} (hr : 2 ≤ r) :
    160 * r ^ 2 ≤ 2 ^ (16 * (16 * r - 2)) := by
  have h1 : 160 * r ^ 2 ≤ 2 ^ (16 * r) := by
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk2 : 2 ≤ k := hk
      have hsq : 160 * (k + 1) ^ 2 ≤ 4 * (160 * k ^ 2) := by nlinarith
      have hpow : 4 * 2 ^ (16 * k) ≤ 2 ^ (16 * (k + 1)) := by
        rw [show 16 * (k + 1) = 16 * k + 16 by omega, pow_add]
        have : 4 ≤ 2 ^ 16 := by norm_num
        nlinarith [Nat.one_le_pow (16 * k) 2 (by norm_num)]
      omega
  have h2 : 16 * r ≤ 16 * (16 * r - 2) := by omega
  exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)

/-- §3.3 record-count margin (`b ≤ t / 4`): for `r ≥ 2` and `0 < p ≤ 2^(-16)`,
`40 * r^2 * p^(-2) ≤ p^(-16 * r) / 4`. -/
theorem section33_record_bound_margin {r : ℕ} (hr : 2 ≤ r) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ (2 : ℝ) ^ (-16 : ℤ)) :
    40 * (r : ℝ) ^ 2 * p ^ (-2 : ℤ) ≤ p ^ (-(16 * (r : ℤ))) / 4 := by
  have hinv : (2 : ℝ) ^ (16 : ℕ) ≤ p⁻¹ := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-16 : ℤ) := by positivity
    rw [show (2 : ℝ) ^ (16 : ℕ) = ((2 : ℝ) ^ (-16 : ℤ))⁻¹ by norm_num]
    exact inv_anti₀ hp0 hp
  have hpow_nat : ((160 * r ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (16 * (16 * r - 2)) := by
    exact_mod_cast nat_r_sq_le_pow_two hr
  have hpow_p : (2 : ℝ) ^ (16 * (16 * r - 2)) ≤ (p⁻¹) ^ (16 * r - 2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hinv (16 * r - 2)
  have h160 : (160 : ℝ) * (r : ℝ) ^ 2 ≤ (p⁻¹) ^ (16 * r - 2) := by
    have hcast : ((160 * r ^ 2 : ℕ) : ℝ) = (160 : ℝ) * (r : ℝ) ^ 2 := by push_cast; ring
    linarith
  have hrewrite : (p⁻¹) ^ (16 * r - 2) * p ^ (-2 : ℤ) = p ^ (-(16 * (r : ℤ))) := by
    rw [inv_pow, ← zpow_natCast p, ← zpow_neg, ← zpow_add₀ hp0.ne']
    congr 1
    omega
  have hp2pos : 0 < p ^ (-2 : ℤ) := zpow_pos hp0 _
  have hmul := mul_le_mul_of_nonneg_right h160 hp2pos.le
  rw [hrewrite] at hmul
  linarith

/-- §3.3 six-vertex counting margin (`m^6 · p^(128 r^2) < 1/4` for `|F| ≤ 6`):
using `m ≤ 2 · p^(-16 r^2)`, we have `64 · p^(32 r^2) < 1/4` for all `r ≥ 2` and `0 < p ≤ 2^(-16)`. -/
theorem section33_six_vertex_margin {r : ℕ} (hr : 2 ≤ r) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ (2 : ℝ) ^ (-16 : ℤ)) :
    (2 * p ^ (-(16 * (r : ℤ) ^ 2))) ^ 6 * p ^ (128 * (r : ℤ) ^ 2) < 1 / 4 := by
  have hpow : (2 * p ^ (-(16 * (r : ℤ) ^ 2))) ^ 6 * p ^ (128 * (r : ℤ) ^ 2) =
      64 * p ^ (32 * r ^ 2) := by
    rw [mul_pow, mul_assoc, ← zpow_natCast (p ^ _), ← zpow_mul, ← zpow_add₀ hp0.ne']
    have hexp : -(16 * (r : ℤ) ^ 2) * (6 : ℕ) + 128 * (r : ℤ) ^ 2 = ((32 * r ^ 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hexp, zpow_natCast]
    norm_num
  rw [hpow]
  have hp1 : p ≤ (1 / 2 : ℝ) := by
    calc p ≤ (2 : ℝ) ^ (-16 : ℤ) := hp
      _ ≤ 1 / 2 := by norm_num
  have hr2 : 9 ≤ 32 * r ^ 2 := by nlinarith
  have hle : p ^ (32 * r ^ 2) ≤ (1 / 2 : ℝ) ^ 9 := by
    calc p ^ (32 * r ^ 2) ≤ (1 / 2 : ℝ) ^ (32 * r ^ 2) :=
          pow_le_pow_left₀ hp0.le hp1 _
      _ ≤ (1 / 2 : ℝ) ^ 9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr2
  linarith [show (64 : ℝ) * (1 / 2 : ℝ) ^ 9 < 1 / 4 by norm_num]

/-- §6.5 polynomial trace bounds: for all integers `n ≥ 1, h ≥ 1` with `U = n + h + 2`,
`(n + 1)(64nh + 1)h(h + 1) ≤ U^10`, `12(4h + 2)nh^2 ≤ U^8`, and `25 ≤ U^3`. -/
theorem section65_poly_bounds {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) :
    let U := n + h + 2
    (n + 1) * (64 * n * h + 1) * h * (h + 1) ≤ U ^ 10 ∧
    12 * (4 * h + 2) * n * h ^ 2 ≤ U ^ 8 ∧
    25 ≤ U ^ 3 := by
  dsimp only
  set U := n + h + 2
  have hU4 : 4 ≤ U := by omega
  have hU_n1 : n + 1 ≤ U := by omega
  have hU_h : h ≤ U := by omega
  have hU_h1 : h + 1 ≤ U := by omega
  have hU_64 : 64 * n * h + 1 ≤ U ^ 7 := by
    have h65 : 65 ≤ U ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : 0 ≤ 4) hU4 5]
    have hnh : n * h ≤ U ^ 2 := by nlinarith
    have h1 : 64 * n * h + 1 ≤ 65 * (n * h) := by nlinarith
    calc 64 * n * h + 1 ≤ 65 * (n * h) := h1
      _ ≤ U ^ 5 * U ^ 2 := Nat.mul_le_mul h65 hnh
      _ = U ^ 7 := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc (n + 1) * (64 * n * h + 1) * h * (h + 1)
        ≤ U * U ^ 7 * U * U := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU_n1 hU_64) hU_h) hU_h1
      _ = U ^ 10 := by ring
  · have h4h2 : 12 * (4 * h + 2) ≤ U ^ 5 := by
      have h72 : 72 ≤ U ^ 4 := by
        have : 4 ^ 4 ≤ U ^ 4 := Nat.pow_le_pow_left hU4 4
        omega
      have hlin : 12 * (4 * h + 2) ≤ 72 * U := by omega
      calc 12 * (4 * h + 2) ≤ 72 * U := hlin
        _ ≤ U ^ 4 * U := Nat.mul_le_mul_right U h72
        _ = U ^ 5 := by ring
    calc 12 * (4 * h + 2) * n * h ^ 2
        ≤ U ^ 5 * U * U ^ 2 := by
          exact Nat.mul_le_mul (Nat.mul_le_mul h4h2 (by omega : n ≤ U)) (Nat.pow_le_pow_left hU_h 2)
      _ = U ^ 8 := by ring
  · have : 4 ^ 3 ≤ U ^ 3 := Nat.pow_le_pow_left hU4 3
    omega

/-- §8 comb width bound (explicitly using `z ≥ k^(-1/2)` from `k ≥ z^(-2)`):
for `0 < z ≤ 2^(-24)`, `k ≥ z^(-2)`, and `W > 0`, we have `z^16 * W / (2 * k^2) ≥ W / k^11`. -/
theorem section8_comb_width_bound {z k W : ℝ}
    (hz0 : 0 < z) (hz : z ≤ (2 : ℝ) ^ (-24 : ℤ))
    (hk : z ^ (-2 : ℤ) ≤ k) (hW : 0 < W) :
    k ^ (-1 / 2 : ℝ) ≤ z ∧ W / k ^ 11 ≤ z ^ 16 * W / (2 * k ^ 2) := by
  have hk_ge2 : (2 : ℝ) ≤ k := by
    have h1 : (2 : ℝ) ^ (48 : ℕ) ≤ z ^ (-2 : ℤ) := by
      have hinv : (2 : ℝ) ^ (24 : ℕ) ≤ z⁻¹ := by
        rw [show (2 : ℝ) ^ (24 : ℕ) = ((2 : ℝ) ^ (-24 : ℤ))⁻¹ by norm_num]
        exact inv_anti₀ hz0 hz
      have hsq : ((2 : ℝ) ^ (24 : ℕ)) ^ 2 ≤ (z⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      have hz2 : (z⁻¹) ^ 2 = z ^ (-2 : ℤ) := by rw [inv_pow, ← zpow_natCast, ← zpow_neg]; norm_num
      rw [hz2] at hsq
      linarith [show ((2 : ℝ) ^ (24 : ℕ)) ^ 2 = (2 : ℝ) ^ (48 : ℕ) by norm_num]
    linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) by norm_num]
  have hkpos : 0 < k := by linarith
  have hz_ge : k ^ (-1 / 2 : ℝ) ≤ z := by
    have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    have hstep1 : k ^ (-1 / 2 : ℝ) ≤ (z ^ (-2 : ℤ)) ^ (-1 / 2 : ℝ) := by
      have hpos : 0 < z ^ (-2 : ℤ) := zpow_pos hz0 _
      rw [hneg, Real.rpow_neg hkpos.le, Real.rpow_neg hpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_le_rpow hpos.le hk (by norm_num))
    have hstep2 : (z ^ (-2 : ℤ)) ^ (-1 / 2 : ℝ) = z := by
      rw [show z ^ (-2 : ℤ) = z ^ (-2 : ℝ) by norm_cast, ← Real.rpow_mul hz0.le]
      norm_num
    linarith
  refine ⟨hz_ge, ?_⟩
  have hk_inv8 : (1 / k) ^ 8 ≤ z ^ 16 := by
    have h1 : (k ^ (-1 / 2 : ℝ)) ^ (16 : ℕ) ≤ z ^ 16 :=
      pow_le_pow_left₀ (Real.rpow_pos_of_pos hkpos _).le hz_ge 16
    have h2 : (k ^ (-1 / 2 : ℝ)) ^ (16 : ℕ) = (1 / k) ^ 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
      have hneg8 : (-1 / 2 : ℝ) * (16 : ℕ) = -(8 : ℝ) := by norm_num
      rw [hneg8, Real.rpow_neg hkpos.le, one_div, inv_pow]
      norm_cast
    linarith
  have hk_pow : 2 ≤ k ^ 1 := by simpa using hk_ge2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmain : 2 * k ^ 2 ≤ z ^ 16 * k ^ 11 := by
    have hk8pos : (0 : ℝ) < k ^ 8 := by positivity
    have h1 : 1 ≤ z ^ 16 * k ^ 8 := by
      have hm := mul_le_mul_of_nonneg_right hk_inv8 hk8pos.le
      have hcancel : (1 / k) ^ 8 * k ^ 8 = 1 := by field_simp [hkpos.ne']
      linarith
    have h2 : 2 * k ^ 2 ≤ k ^ 3 := by nlinarith
    calc 2 * k ^ 2 ≤ k ^ 3 := h2
      _ = 1 * k ^ 3 := (one_mul _).symm
      _ ≤ (z ^ 16 * k ^ 8) * k ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = z ^ 16 * k ^ 11 := by ring
  nlinarith

/-! ### Complete Non-Circular Constant Chain (Parametric in `lam ≥ 1`) -/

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

/-- Exact recurrence for `b_i` in §3.1: `b_0 = 1`, `b_{i+1} = b_i + 6(202 + 2 b_i) + 7`. -/
def bSeq : ℕ → ℕ
  | 0 => 1
  | i + 1 => bSeq i + 6 * (202 + 2 * bSeq i) + 7

theorem bSeq_ge_one (i : ℕ) : 1 ≤ bSeq i := by
  induction i with
  | zero => decide
  | succ k ih =>
    change 1 ≤ bSeq k + 6 * (202 + 2 * bSeq k) + 7
    omega

/-- Reversal operator for §5.3 (`b ↦ 16 * (b + 8)` iterated `n` times). -/
def alignRev : ℕ → ℕ → ℕ
  | 0, q => q
  | n + 1, q => alignRev n (16 * (q + 8))

/-- Reversal operator for §6.1 selection (`b ↦ 2 * (b + 3)` iterated `n` times). -/
def selRev : ℕ → ℕ → ℕ
  | 0, q => q
  | n + 1, q => selRev n (2 * (q + 3))

/-- §6.5 reversal chain: 10 alignment reversals + 20 common pins + 6 selection reversals fit
inside `constD lam` for every `lam : ℕ`. -/
theorem section65_reversal_chain (lam : ℕ) :
    let T := constTstar lam
    let q1 := alignRev 10 T
    let q2 := selRev 6 (q1 + 20)
    q1 ≤ 16 ^ 10 * (T + 10) ∧
    q2 ≤ 64 * (26 + 16 ^ 10 * (T + 10)) ∧
    constC lam + q2 + 3 ≤ constD lam := by
  dsimp only [alignRev, selRev, constD, constTstar, constC, constO]
  omega

/-- Abstract algebraic core of the constant-chain inequalities (avoids unfolding `16^10`). -/
theorem constant_chain_core {lam C a0 Ls B Ds E M A : ℕ}
    (hlam : 1 ≤ lam)
    (hC : C = 8 * (lam + 24))
    (ha0 : a0 = 128 * C ^ 2)
    (hB : B = lam + 100 * (a0 + Ls + 1))
    (hDs : Ds = 4 * B)
    (hE : E = (4 * Ds + 8) * (3 * Ds + 10))
    (hM : M = 100 * (C + a0 + 1))
    (hA : A = 10 * (M + 1) * (8 * E + 100 * a0 + 100)) :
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
    A ≥ 16 * a0 + 8 * E * (M + 1) + 2 := by
  have hC200 : 200 ≤ C := by omega
  have ha0_ge : 128 * 200 ^ 2 ≤ a0 := by
    have : 200 ^ 2 ≤ C ^ 2 := Nat.pow_le_pow_left hC200 2
    omega
  have hB1 : 1 ≤ B := by omega
  have hM1 : 1 ≤ M := by omega
  have hE1 : 1 ≤ E := by
    have h1 : 1 ≤ 4 * Ds + 8 := by omega
    have h2 : 1 ≤ 3 * Ds + 10 := by omega
    rw [hE]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hE, hDs]; nlinarith
  · rw [hE]; nlinarith
  · rw [hE]; nlinarith
  · omega
  · omega
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith

/-- Complete non-circular constant chain verification across §§4.2, 8, and 9 for EVERY `lam ≥ 1`
(including the explicit `lam = bSeq 400 + 1`). -/
theorem constant_chain_all_inequalities (lam : ℕ) (hlam : 1 ≤ lam) :
    let C := constC lam
    let a0 := constA0 lam
    let Ls := constLstar lam
    let B := constB lam
    let Ds := constDstar lam
    let E := constE lam
    let M := constM lam
    let A := constA lam
    -- §4.2 pentagon comb margin: 96(C - 4) > 2 lam and C > 8
    96 * (C - 4) > 2 * lam ∧ 8 < C ∧
    -- §8 restart & refinement margins
    B ≥ 16 * a0 + 1 ∧
    B ≥ 2 * Ls + 12 ∧
    4 * B ≥ B + 2 * Ls + 20 ∧
    4 * B ≥ B + 16 * a0 + 3 ∧
    Ds + 2 * B * (4 * Ds + 7) + 2 < E ∧
    Ds * (4 * Ds + 8) ≤ E ∧
    2 * Ds ≤ E ∧
    -- §9 completion & outside-vertex margins
    M > 16 * a0 + 8 ∧
    M - 1 > 17 * C ∧
    A ≥ 8 * E * (M + 1) + 1 ∧
    A ≥ 16 * a0 + (M + 1) * (8 * E + 1) + 3 ∧
    A ≥ 16 * a0 + 8 * E * (M + 1) + 2 :=
  constant_chain_core hlam rfl rfl rfl rfl rfl rfl rfl

end EhC5Leaf
