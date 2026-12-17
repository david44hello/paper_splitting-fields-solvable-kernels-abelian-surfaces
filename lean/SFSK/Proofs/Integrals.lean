-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Elementary integrals

The folded semicircle `∫₀² √(4 - x²) dx = π`, and integrals of cosine modes and of the symmetric
trace characters `C_m(2 cos θ) = U_m(cos θ)` against the densities `(1 ∓ cos 2θ)/π` on `[0, π]`.

The basic tool is `∫₀^π cos(mθ) dθ = π·[m = 0]` for an integer `m`, together with the
product-to-sum formula `cos a cos b = (cos(a + b) + cos(a - b))/2`.
-/

@[expose] public section

open Real

namespace SFSK

/-! ## Basic cosine integrals -/

/-- Any continuous function is interval integrable on `[0, π]`. -/
theorem h5_ii {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume 0 π :=
  hf.intervalIntegrable _ _

/-- `∫₀^π cos(mθ) dθ = π` if `m = 0` and `0` otherwise, for an integer frequency `m`. -/
theorem h5_int_cos (c : ℝ) (m : ℤ) (hc : c = m) :
    ∫ θ in (0 : ℝ)..π, cos (c * θ) = if m = 0 then π else 0 := by
  subst hc
  split_ifs with hm
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hm', integral_cos]
    simp [Real.sin_int_mul_pi]

/-- Product to sum. -/
theorem h5_cos_mul_cos (a b : ℝ) : cos a * cos b = (cos (a + b) + cos (a - b)) / 2 := by
  rw [cos_add, cos_sub]; ring

/-- `∫₀^π cos(kθ) cos(lθ) dθ` for integer frequencies `k, l`. -/
theorem h5_int_cos_mul_cos (a b : ℝ) (k l : ℤ) (ha : a = k) (hb : b = l) :
    ∫ θ in (0 : ℝ)..π, cos (a * θ) * cos (b * θ) =
      ((if k + l = 0 then π else 0) + (if k - l = 0 then π else 0)) / 2 := by
  have hpt : ∀ θ : ℝ, cos (a * θ) * cos (b * θ) =
      (cos (((k + l : ℤ) : ℝ) * θ) + cos (((k - l : ℤ) : ℝ) * θ)) / 2 := by
    intro θ
    rw [h5_cos_mul_cos, ha, hb]
    push_cast
    rw [add_mul, sub_mul]
  simp_rw [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (h5_ii (by fun_prop))
    (h5_ii (by fun_prop)), h5_int_cos _ (k + l) rfl, h5_int_cos _ (k - l) rfl]

/-- `∫₀^π cos(2θ) dθ = 0`. -/
theorem h5_int_cos_two : ∫ θ in (0 : ℝ)..π, cos (2 * θ) = 0 := by
  rw [h5_int_cos 2 2 (by norm_num)]; norm_num

/-- `∫₀^π cos(nθ) (1 + cos 2θ) dθ`, split into its two pieces, for a natural frequency `n`. -/
theorem h5_int_mode (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos ((n : ℝ) * θ) + cos ((n : ℝ) * θ) * cos (2 * θ) =
      (if n = 0 then π else 0) + (if n = 2 then π / 2 else 0) := by
  rw [intervalIntegral.integral_add (h5_ii (by fun_prop)) (h5_ii (by fun_prop)),
    h5_int_cos _ n (by push_cast; rfl), h5_int_cos_mul_cos _ 2 n 2 (by push_cast; rfl) (by norm_num)]
  have h1 : ¬ ((n : ℤ) + 2 = 0) := by omega
  rw [ite_eq_right h1]
  by_cases h0 : n = 0
  · subst h0; norm_num
  · by_cases h2 : n = 2
    · subst h2; norm_num
    · have h3 : ¬ ((n : ℤ) - 2 = 0) := by omega
      have h4 : ¬ ((n : ℤ) = 0) := by omega
      rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h0, ite_eq_right h2]; norm_num

/-! ## §6.4: the folded semicircle -/

/-- `∫₀² √(4 - x²) dx = π`, by the substitution `x = 2 sin t`. -/
theorem h5_semicircle : ∫ x in (0 : ℝ)..2, √(4 - x ^ 2) = π := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun t => 2 * sin t) (2 * cos t) t :=
    fun t _ => (hasDerivAt_sin t).const_mul 2
  calc ∫ x in (0 : ℝ)..2, √(4 - x ^ 2)
      = ∫ x in (2 * sin 0)..(2 * sin (π / 2)), √(4 - x ^ 2) := by simp
    _ = ∫ t in (0 : ℝ)..(π / 2), (fun x => √(4 - x ^ 2)) (2 * sin t) * (2 * cos t) :=
        (intervalIntegral.integral_comp_mul_deriv hd (by fun_prop) (by fun_prop)).symm
    _ = ∫ t in (0 : ℝ)..(π / 2), 4 * cos t ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by positivity)] at ht
        have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
        have hsq : 4 - (2 * sin t) ^ 2 = (2 * cos t) ^ 2 := by nlinarith [sin_sq_add_cos_sq t]
        simp only
        rw [hsq, Real.sqrt_sq (by positivity)]
        ring
    _ = π := by
        rw [intervalIntegral.integral_const_mul, integral_cos_sq]
        simp
        ring

theorem sec6_4_folded_semicircle_proof :
    ∫ x in (0 : ℝ)..2, Real.sqrt (4 - x ^ 2) / Real.pi = 1 := by
  rw [intervalIntegral.integral_div, h5_semicircle, div_self pi_ne_zero]

/-! ## §7.2(c): cosine modes against the Sato–Tate density -/

theorem sec7_2c_cosine_modes_proof :
    (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos (2 * θ)) / Real.pi) = 1 ∧
      (∀ d k : ℕ, 3 ≤ d → 1 ≤ k →
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k * d : ℕ) * θ) * (1 - Real.cos (2 * θ)) / Real.pi = 0) ∧
      (∫ θ in (0 : ℝ)..Real.pi, 2 * Real.cos (2 * θ) * (1 - Real.cos (2 * θ)) / Real.pi) = -1 := by
  have h22 : ∫ θ in (0 : ℝ)..π, cos (2 * θ) * cos (2 * θ) = π / 2 := by
    rw [h5_int_cos_mul_cos 2 2 2 2 (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
      (h5_ii (by fun_prop)), h5_int_cos_two]
    simp [pi_ne_zero]
  · intro d k hd hk
    have hn : 3 ≤ k * d := by nlinarith
    set n := k * d with hn_def
    have h1 : ∫ θ in (0 : ℝ)..π, cos ((n : ℝ) * θ) = 0 := by
      rw [h5_int_cos _ n (by push_cast; rfl)]
      rw [ite_eq_right (by omega)]
    have h3 : ∫ θ in (0 : ℝ)..π, cos ((n : ℝ) * θ) * cos (2 * θ) = 0 := by
      rw [h5_int_cos_mul_cos _ 2 n 2 (by push_cast; rfl) (by norm_num)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    have hpt : ∀ θ : ℝ, cos ((n : ℝ) * θ) * (1 - cos (2 * θ)) / π =
        (cos ((n : ℝ) * θ) - cos ((n : ℝ) * θ) * cos (2 * θ)) / π := by
      intro θ; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (h5_ii (by fun_prop))
      (h5_ii (by fun_prop)), h1, h3]
    simp
  · have hpt : ∀ θ : ℝ, 2 * cos (2 * θ) * (1 - cos (2 * θ)) / π =
        (2 * cos (2 * θ) - 2 * (cos (2 * θ) * cos (2 * θ))) / π := by
      intro θ; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (h5_ii (by fun_prop))
      (h5_ii (by fun_prop)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, h5_int_cos_two, h22]
    field_simp
    ring

/-! ## §7.4(c): symmetric means against the density `(1 + cos 2θ)/π` -/

/-- `C_m(2 cos θ) = U_m(cos θ)`. -/
theorem h5_chebU_cos (m : ℕ) (θ : ℝ) :
    chebU m (2 * cos θ) = (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (cos θ) := by
  unfold chebU
  rw [show 2 * cos θ / 2 = cos θ by ring]

/-- `C_{m+2}(2 cos θ) = 2 cos((m + 2)θ) + C_m(2 cos θ)`, from `U_{m+2} = 2 T_{m+2} + U_m`. -/
theorem h5_chebU_add_two (m : ℕ) (θ : ℝ) :
    chebU (m + 2) (2 * cos θ) = 2 * cos (((m + 2 : ℕ) : ℝ) * θ) + chebU m (2 * cos θ) := by
  rw [h5_chebU_cos, h5_chebU_cos]
  have h := congrArg (Polynomial.eval (cos θ))
    (Polynomial.Chebyshev.U_eq_two_mul_T_add_U ℝ (m : ℤ))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.Chebyshev.T_real_cos] at h
  push_cast at h ⊢
  exact h

/-- Continuity of `θ ↦ C_m(2 cos θ)`. -/
theorem h5_chebU_continuous (m : ℕ) : Continuous fun θ : ℝ => chebU m (2 * cos θ) := by
  unfold chebU
  exact (Polynomial.continuous _).comp (by fun_prop)

/-- The mean of `C_m(2 cos θ)` against `(1 + cos 2θ)/π`. -/
noncomputable def h5_F (m : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, chebU m (2 * cos θ) * (1 + cos (2 * θ)) / π

/-- Mean of a single cosine mode `cos(nθ)` (times `π`). -/
theorem h5_mode_mean (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos ((n : ℝ) * θ) * (1 + cos (2 * θ)) / π =
      ((if n = 0 then π else 0) + (if n = 2 then π / 2 else 0)) / π := by
  have hpt : ∀ θ : ℝ, cos ((n : ℝ) * θ) * (1 + cos (2 * θ)) / π =
      (cos ((n : ℝ) * θ) + cos ((n : ℝ) * θ) * cos (2 * θ)) / π := by
    intro θ; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_div, h5_int_mode]

/-- The recursion `F(m + 2) = F(m) + 2 · (mean of cos((m + 2)θ))`. -/
theorem h5_F_add_two (m : ℕ) :
    h5_F (m + 2) = h5_F m +
      2 * (((if m + 2 = 0 then π else 0) + (if m + 2 = 2 then π / 2 else 0)) / π) := by
  unfold h5_F
  have hpt : ∀ θ : ℝ, chebU (m + 2) (2 * cos θ) * (1 + cos (2 * θ)) / π =
      chebU m (2 * cos θ) * (1 + cos (2 * θ)) / π +
        2 * (cos (((m + 2 : ℕ) : ℝ) * θ) * (1 + cos (2 * θ)) / π) := by
    intro θ; rw [h5_chebU_add_two]; ring
  simp_rw [hpt]
  have hc := h5_chebU_continuous m
  rw [intervalIntegral.integral_add (h5_ii (by fun_prop)) (h5_ii (by fun_prop)),
    intervalIntegral.integral_const_mul, h5_mode_mean]

theorem h5_F_zero : h5_F 0 = 1 := by
  have h := h5_mode_mean 0
  unfold h5_F
  have hpt : ∀ θ : ℝ, chebU 0 (2 * cos θ) * (1 + cos (2 * θ)) / π =
      cos (((0 : ℕ) : ℝ) * θ) * (1 + cos (2 * θ)) / π := by
    intro θ; simp [chebU]
  simp_rw [hpt]
  rw [h]
  simp [pi_ne_zero]

theorem h5_F_one : h5_F 1 = 0 := by
  have h := h5_mode_mean 1
  unfold h5_F
  have hpt : ∀ θ : ℝ, chebU 1 (2 * cos θ) * (1 + cos (2 * θ)) / π =
      2 * (cos (((1 : ℕ) : ℝ) * θ) * (1 + cos (2 * θ)) / π) := by
    intro θ; simp [chebU]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, h]
  simp

theorem h5_F_odd (n : ℕ) : h5_F (2 * n + 1) = 0 := by
  induction n with
  | zero => exact h5_F_one
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, h5_F_add_two, ih]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

theorem h5_F_even (n : ℕ) : h5_F (2 * n + 2) = 2 := by
  induction n with
  | zero =>
    rw [show 2 * 0 + 2 = 0 + 2 by ring, h5_F_add_two, h5_F_zero]
    rw [ite_eq_right (by omega), ite_eq_left rfl]
    field_simp
    ring
  | succ n ih =>
    rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, h5_F_add_two, ih]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

theorem sec7_4c_obstruction_measure_proof :
    (∫ θ in (0 : ℝ)..Real.pi, (1 + Real.cos (2 * θ)) / Real.pi) = 1 ∧
      (∀ m : ℕ, Odd m →
        ∫ θ in (0 : ℝ)..Real.pi, chebU m (2 * Real.cos θ) * (1 + Real.cos (2 * θ)) / Real.pi = 0) ∧
      (∀ m : ℕ, Even m → 2 ≤ m →
        ∫ θ in (0 : ℝ)..Real.pi, chebU m (2 * Real.cos θ) * (1 + Real.cos (2 * θ)) / Real.pi = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
      (h5_ii (by fun_prop)), h5_int_cos_two]
    simp [pi_ne_zero]
  · intro m hm
    obtain ⟨n, rfl⟩ := hm
    exact h5_F_odd n
  · intro m hm h2
    obtain ⟨r, rfl⟩ := hm
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have h := h5_F_even n
    rw [show 2 * n + 2 = n + 1 + (n + 1) by ring] at h
    exact h

end SFSK
