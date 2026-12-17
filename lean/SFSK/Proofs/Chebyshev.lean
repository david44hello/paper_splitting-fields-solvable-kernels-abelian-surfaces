-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Chebyshev characters and polynomial identities

Proofs of the identities for the trace characters `C_m` (`chebC`, `chebU`), the character identity
of Appendix A.3 and the rows of `Q_*` in Appendix B.4.
-/

@[expose] public section

namespace SFSK

/-! ### The recurrence of `chebC` -/

section chebC

variable {R : Type*} [CommRing R]

theorem h6_C0 (u : R) : chebC u 0 = 1 := rfl

theorem h6_C1 (u : R) : chebC u 1 = u := rfl

theorem h6_rec (u : R) (m : ℕ) : chebC u (m + 2) = u * chebC u (m + 1) - chebC u m := rfl

/-- The addition formula `C_{m+n+2} = C_{m+1} C_{n+1} - C_m C_n`. -/
theorem h6_add (u : R) (n : ℕ) : ∀ m : ℕ,
    chebC u (m + n + 2) = chebC u (m + 1) * chebC u (n + 1) - chebC u m * chebC u n
  | 0 => by
    show chebC u (0 + n + 2) = u * chebC u (n + 1) - 1 * chebC u n
    rw [Nat.zero_add, h6_rec]
    ring
  | 1 => by
    show chebC u (1 + n + 2) = (u * u - 1) * chebC u (n + 1) - u * chebC u n
    rw [show 1 + n + 2 = (n + 1) + 2 by omega, h6_rec, h6_rec]
    ring
  | m + 2 => by
    have e1 : chebC u (m + 2 + n + 2) = u * chebC u (m + 1 + n + 2) - chebC u (m + n + 2) := by
      have h := h6_rec u (m + n + 2)
      rw [show m + n + 2 + 2 = m + 2 + n + 2 by omega,
        show m + n + 2 + 1 = m + 1 + n + 2 by omega] at h
      exact h
    have h1 : chebC u (m + 1 + n + 2) =
        chebC u (m + 2) * chebC u (n + 1) - chebC u (m + 1) * chebC u n := h6_add u n (m + 1)
    have h0 : chebC u (m + n + 2) =
        chebC u (m + 1) * chebC u (n + 1) - chebC u m * chebC u n := h6_add u n m
    have e2 : chebC u (m + 2 + 1) = u * chebC u (m + 2) - chebC u (m + 1) := h6_rec u (m + 1)
    have e3 : chebC u (m + 2) = u * chebC u (m + 1) - chebC u m := h6_rec u m
    linear_combination e1 + u * h1 - h0 - chebC u (n + 1) * e2 + chebC u n * e3

/-- §6.4(c): `C_{b+1}² - C_b² = C_{2b+2}`. -/
theorem sec6_4c_square_difference_proof {R : Type*} [CommRing R] (u : R) (b : ℕ) :
    chebC u (b + 1) ^ 2 - chebC u b ^ 2 = chebC u (2 * b + 2) := by
  rw [two_mul, h6_add u b b]
  ring

/-! ### Appendix B.2 -/

/-- The convolution `E_m = ∑_{i ≤ m} C_{m-i} g_i` satisfies `E_{n+2} = u E_{n+1} - E_n + g_{n+2}`. -/
theorem h6_conv_rec (u : R) (g : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2 + 1), chebC u (n + 2 - i) * g i =
      u * ∑ i ∈ Finset.range (n + 1 + 1), chebC u (n + 1 - i) * g i
        - ∑ i ∈ Finset.range (n + 1), chebC u (n - i) * g i + g (n + 2) := by
  have hsum : ∑ i ∈ Finset.range (n + 1), chebC u (n + 2 - i) * g i =
      ∑ i ∈ Finset.range (n + 1), (u * (chebC u (n + 1 - i) * g i) - chebC u (n - i) * g i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 2 - i = (n - i) + 2 by omega, show n + 1 - i = (n - i) + 1 by omega, h6_rec]
    ring
  rw [Finset.sum_range_succ (n := n + 2), Finset.sum_range_succ (n := n + 1),
    Finset.sum_range_succ (n := n + 1), hsum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    show n + 2 - (n + 2) = 0 by omega, show n + 2 - (n + 1) = 1 by omega,
    show n + 1 - (n + 1) = 0 by omega, h6_C0, h6_C1]
  ring

/-- Two sequences with the same two initial values and the same inhomogeneous two-step
recurrence agree. -/
theorem h6_twostep (u : R) (g a b : ℕ → R) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (ha : ∀ n, a (n + 2) = u * a (n + 1) - a n + g (n + 2))
    (hb : ∀ n, b (n + 2) = u * b (n + 1) - b n + g (n + 2)) : ∀ m, a m = b m
  | 0 => h0
  | 1 => h1
  | n + 2 => by rw [ha, hb, h6_twostep u g a b h0 h1 ha hb (n + 1), h6_twostep u g a b h0 h1 ha hb n]

end chebC

/-- Appendix B.2, (B.1). -/
theorem appB2_recurrence_proof {R : Type*} [CommRing R] (U : R) (S : ℕ → R)
    (hS : ∀ i ≤ 4, S i = chebC U i) (m : ℕ) :
    S m - chebC U m = ∑ i ∈ Finset.Icc 5 m, chebC U (m - i) * (S i - U * S (i - 1) + S (i - 2)) := by
  classical
  set g : ℕ → R := fun i ↦ if 5 ≤ i then S i - U * S (i - 1) + S (i - 2) else 0 with hg
  have hE : ∑ i ∈ Finset.Icc 5 m, chebC U (m - i) * (S i - U * S (i - 1) + S (i - 2)) =
      ∑ i ∈ Finset.range (m + 1), chebC U (m - i) * g i := by
    have hset : Finset.Icc 5 m = (Finset.range (m + 1)).filter (fun i ↦ 5 ≤ i) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hg]
    split_ifs <;> simp
  rw [hE]
  refine h6_twostep U g (fun m ↦ S m - chebC U m)
    (fun m ↦ ∑ i ∈ Finset.range (m + 1), chebC U (m - i) * g i) ?_ ?_ ?_ ?_ m
  · simp [hS 0 (by norm_num), hg]
  · simp [hS 1 (by norm_num), Finset.sum_range_succ, hg]
  · intro n
    by_cases hn : 5 ≤ n + 2
    · simp only [hg, hn, ↓reduceIte, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
        h6_rec]
      ring
    · simp only [hg, hn, ↓reduceIte, hS (n + 2) (by omega), hS (n + 1) (by omega), hS n (by omega),
        h6_rec]
      ring
  · intro n
    exact h6_conv_rec U g n

/-! ### Section 7: the character bounds -/

open Polynomial.Chebyshev in
/-- `|U_m(t)| ≤ m + 1` on `[-1, 1]`, from `U_{m+1} = X U_m + T_{m+1}` and `|T_{m+1}| ≤ 1`. -/
theorem h6_abs_U_le (m : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |(U ℝ (m : ℤ)).eval t| ≤ m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hT := abs_eval_T_real_le_one ((m : ℤ) + 1) ht
    push_cast
    rw [U_eq_X_mul_U_add_T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    have h1 : |t * (U ℝ (m : ℤ)).eval t| ≤ (m : ℝ) + 1 := by
      rw [abs_mul]
      calc |t| * |(U ℝ (m : ℤ)).eval t| ≤ 1 * ((m : ℝ) + 1) :=
            mul_le_mul ht ih (abs_nonneg _) zero_le_one
        _ = (m : ℝ) + 1 := one_mul _
    linarith [abs_add_le (t * (U ℝ (m : ℤ)).eval t) ((T ℝ ((m : ℤ) + 1)).eval t)]

theorem h6_chebU_bound (m : ℕ) (z : ℝ) (hz : |z| ≤ 2) : |chebU m z| ≤ m + 1 := by
  apply h6_abs_U_le
  rw [abs_div, abs_two]
  linarith

theorem h6_chebU_cos (m : ℕ) (θ : ℝ) :
    chebU m (2 * Real.cos θ) = (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ) := by
  rw [chebU, show 2 * Real.cos θ / 2 = Real.cos θ by ring]

theorem h6_pos_one (z b : ℝ) (hz : |z| ≤ 2) (hb : |b| < 1 / 5) : 0 < 1 + b * chebU 4 z := by
  have hC : |chebU 4 z| ≤ 5 := by
    have := h6_chebU_bound 4 z hz
    norm_num at this
    linarith
  have hmul : |b| * |chebU 4 z| ≤ |b| * 5 := mul_le_mul_of_nonneg_left hC (abs_nonneg b)
  have habs : |b * chebU 4 z| < 1 := by rw [abs_mul]; linarith
  linarith [neg_abs_le (b * chebU 4 z)]

theorem h6_pos_two (z₁ z₂ b : ℝ) (hz₁ : |z₁| ≤ 2) (hz₂ : |z₂| ≤ 2) (hb : |b| < 1 / 25) :
    0 < 1 + b * chebU 4 z₁ * chebU 4 z₂ := by
  have hC₁ : |chebU 4 z₁| ≤ 5 := by
    have := h6_chebU_bound 4 z₁ hz₁
    norm_num at this
    linarith
  have hC₂ : |chebU 4 z₂| ≤ 5 := by
    have := h6_chebU_bound 4 z₂ hz₂
    norm_num at this
    linarith
  have hprod : |chebU 4 z₁| * |chebU 4 z₂| ≤ 5 * 5 :=
    mul_le_mul hC₁ hC₂ (abs_nonneg _) (by norm_num)
  have hmul : |b| * (|chebU 4 z₁| * |chebU 4 z₂|) ≤ |b| * (5 * 5) :=
    mul_le_mul_of_nonneg_left hprod (abs_nonneg b)
  have habs : |b * chebU 4 z₁ * chebU 4 z₂| < 1 := by
    rw [abs_mul, abs_mul, mul_assoc]
    linarith
  linarith [neg_abs_le (b * chebU 4 z₁ * chebU 4 z₂)]

open Polynomial.Chebyshev in
/-- §5.2(c), (7.5), §7.4(b),(d). -/
theorem sec7_character_bounds_proof :
    (∀ (m : ℕ) (z : ℝ), |z| ≤ 2 → |chebU m z| ≤ m + 1) ∧
      (∀ m : ℕ, chebU m 2 = m + 1 ∧ chebU m (-2) = (-1) ^ m * (m + 1)) ∧
      (∀ z : ℝ, |z| ≤ 2 → -1 ≤ chebU 2 z ∧ chebU 2 z ≤ 3) ∧
      (∀ (m : ℕ) (θ : ℝ), chebU (m + 2) (2 * Real.cos θ) - chebU m (2 * Real.cos θ) =
        2 * Real.cos ((m + 2 : ℕ) * θ)) ∧
      (∀ z b : ℝ, |z| ≤ 2 → |b| < 1 / 5 → 0 < 1 + b * chebU 4 z) ∧
      (∀ z₁ z₂ b : ℝ, |z₁| ≤ 2 → |z₂| ≤ 2 → |b| < 1 / 25 →
        0 < 1 + b * chebU 4 z₁ * chebU 4 z₂) := by
  refine ⟨h6_chebU_bound, ?_, ?_, ?_, h6_pos_one, h6_pos_two⟩
  · intro m
    constructor
    · rw [chebU, show (2 : ℝ) / 2 = 1 by norm_num, U_eval_one]
      push_cast
      ring
    · rw [chebU, show (-2 : ℝ) / 2 = -1 by norm_num, U_eval_neg_one,
        Int.cast_negOnePow_natCast]
      push_cast
      ring
  · intro z hz
    have h2 : chebU 2 z = z ^ 2 - 1 := by
      rw [chebU, show ((2 : ℕ) : ℤ) = 2 by norm_num, U_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      ring
    obtain ⟨hlo, hhi⟩ := abs_le.mp hz
    rw [h2]
    constructor
    · nlinarith [sq_nonneg z]
    · nlinarith
  · intro m θ
    rw [h6_chebU_cos, h6_chebU_cos, show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring,
      U_eq_two_mul_T_add_U]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, T_real_cos]
    push_cast
    ring

/-! ### Appendix A.3 -/

/-- Appendix A.3: `∧²(Sym³ U) = (det U) Sym⁴ U + (det U)³` at eigenvalues `x, y`. -/
theorem appA3_exterior_square_sym_cube_proof {R : Type*} [CommRing R] (x y : R) :
    Multiset.esymm ({x ^ 3, x ^ 2 * y, x * y ^ 2, y ^ 3} : Multiset R) 2 =
      (x * y) * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) + (x * y) ^ 3 := by
  simp [Multiset.esymm, Multiset.insert_eq_cons, Multiset.powersetCard_one]
  ring

/-! ### Appendix B.4 -/

/-- Appendix B.4, (B.2) and (B.6). -/
theorem appB4_rows_proof {R : Type*} [CommRing R] (t w ω z zi : R) (hω : ω ^ 2 + ω + 1 = 0)
    (hz : z * zi = 1) (hw : w = z + zi) :
    Qstar t w 1 0 = (t ^ 2 - w ^ 2) * (t ^ 2 - 4 * w ^ 2) ∧
      Qstar t w (-1) 0 = t ^ 2 * (t ^ 2 - w ^ 2) ∧
      Qstar t w 1 3 = t ^ 4 - (6 - w ^ 2) * t ^ 2 + (w ^ 2 - 3) ^ 2 ∧
      (ω * z + ω ^ 2 * zi) + (ω ^ 2 * z + ω * zi) = -w ∧
      (ω * z + ω ^ 2 * zi) * (ω ^ 2 * z + ω * zi) = w ^ 2 - 3 ∧
      Qstar (ω * z + ω ^ 2 * zi) w 1 3 = 0 ∧
      Qgamma w w 0 = 0 ∧
      Qgamma (ω * z + ω ^ 2 * zi) w 3 = 0 ∧ Qgamma (ω ^ 2 * z + ω * zi) w 3 = 0 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hsum : (ω * z + ω ^ 2 * zi) + (ω ^ 2 * z + ω * zi) = -w := by
    linear_combination (z + zi) * hω + hw
  have hprod : (ω * z + ω ^ 2 * zi) * (ω ^ 2 * z + ω * zi) = w ^ 2 - 3 := by
    subst hw
    linear_combination (z ^ 2 + zi ^ 2 + ω * z * zi) * hω3 + z * zi * hω - 3 * hz
  have hq₁ : (ω * z + ω ^ 2 * zi) ^ 2 + w * (ω * z + ω ^ 2 * zi) + (w ^ 2 - 3) = 0 := by
    linear_combination (ω * z + ω ^ 2 * zi) * hsum - hprod
  have hq₂ : (ω ^ 2 * z + ω * zi) ^ 2 + w * (ω ^ 2 * z + ω * zi) + (w ^ 2 - 3) = 0 := by
    linear_combination (ω ^ 2 * z + ω * zi) * hsum - hprod
  refine ⟨by unfold Qstar; ring, by unfold Qstar; ring, by unfold Qstar; ring, hsum, hprod,
    ?_, by unfold Qgamma; ring, ?_, ?_⟩
  · unfold Qstar
    linear_combination
      ((ω * z + ω ^ 2 * zi) ^ 2 - w * (ω * z + ω ^ 2 * zi) + (w ^ 2 - 3)) * hq₁
  · unfold Qgamma
    linear_combination hq₁
  · unfold Qgamma
    linear_combination hq₂

end SFSK
