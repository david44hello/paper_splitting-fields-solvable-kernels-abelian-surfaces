-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic checks

Finite and polynomial computations: the quartic `t⁴ - t - 1`, a Hasse-type coefficient, the
exponents modulo three, a trace–determinant congruence and a curve modulo eleven.
-/

@[expose] public section

open Polynomial

namespace SFSK

/-! ## The quartic `t⁴ - t - 1` -/

/-- The modified Sylvester matrix of `t⁴ - t - 1` and its derivative `4t³ - 1`. -/
lemma h4_sylvesterDeriv_quartic :
    (sylvesterDeriv (X ^ 4 - X - 1 : ℤ[X])).reindex
        (finCongr (by rw [show (X ^ 4 - X - 1 : ℤ[X]).natDegree = 4 by compute_degree!]) :
          Fin ((X ^ 4 - X - 1 : ℤ[X]).natDegree - 1 + (X ^ 4 - X - 1 : ℤ[X]).natDegree) ≃ Fin 7)
        (finCongr (by rw [show (X ^ 4 - X - 1 : ℤ[X]).natDegree = 4 by compute_degree!])) =
      !![-1, 0, 0, -1, 0, 0, 0;
         -1, -1, 0, 0, -1, 0, 0;
         0, -1, -1, 0, 0, -1, 0;
         0, 0, -1, 4, 0, 0, -1;
         1, 0, 0, 0, 4, 0, 0;
         0, 1, 0, 0, 0, 4, 0;
         0, 0, 1, 0, 0, 0, 4] := by
  have hf : (X ^ 4 - X - 1 : ℤ[X]).natDegree = 4 := by compute_degree!
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [sylvesterDeriv, hf, OfNat.ofNat_ne_zero, ↓reduceDIte, sylvester, Fin.addCases,
    Nat.add_one_sub_one, Fin.val_castLT, Set.mem_Icc, Fin.val_fin_le, Fin.val_subNat, Fin.val_cast,
    tsub_le_iff_right, coeff_derivative, eq_rec_constant, dite_eq_ite, Nat.reduceMul, Nat.reduceSub,
    Nat.cast_ofNat, Matrix.reindex_apply, finCongr_symm, Matrix.submatrix_apply, finCongr_apply,
    Fin.cast_mk, Matrix.updateRow_apply, Fin.mk.injEq, Matrix.of_apply, Fin.mk_le_mk,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  have hi' : i ∈ Finset.range 7 := Finset.mem_range.mpr hi
  have hj' : j ∈ Finset.range 7 := Finset.mem_range.mpr hj
  fin_cases hi' <;> fin_cases hj' <;>
    simp [coeff_X, coeff_one, coeff_X_pow]

/-- Its determinant, by cofactor expansion along the first row. -/
lemma h4_detA : Matrix.det (!![-1, 0, 0, -1, 0, 0, 0;
         -1, -1, 0, 0, -1, 0, 0;
         0, -1, -1, 0, 0, -1, 0;
         0, 0, -1, 4, 0, 0, -1;
         1, 0, 0, 0, 4, 0, 0;
         0, 1, 0, 0, 0, 4, 0;
         0, 0, 1, 0, 0, 0, 4] : Matrix (Fin 7) (Fin 7) ℤ) = -283 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ]
  simp only [Matrix.det_succ_row_zero (n := 5), Fin.sum_univ_succ]
  simp [Fin.succAbove]
  simp only [Matrix.det_succ_row_zero (n := 4), Fin.sum_univ_succ]
  simp [Fin.succAbove]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ]
  simp [Fin.succAbove]
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove]

lemma h4_discr : discr (X ^ 4 - X - 1 : ℤ[X]) = -283 := by
  have hf : (X ^ 4 - X - 1 : ℤ[X]).natDegree = 4 := by compute_degree!
  rw [discr, ← Matrix.det_reindex_self
    (finCongr (by rw [hf]) :
      Fin ((X ^ 4 - X - 1 : ℤ[X]).natDegree - 1 + (X ^ 4 - X - 1 : ℤ[X]).natDegree) ≃ Fin 7),
    h4_sylvesterDeriv_quartic, hf]
  rw [h4_detA]
  norm_num


/-- `t⁴ - t - 1` has no root modulo two and is not a product of two monic quadratics, hence is
irreducible over `𝔽₂`. -/
lemma h4_irreducible_two : Irreducible (X ^ 4 - X - 1 : (ZMod 2)[X]) := by
  have hdeg : (X ^ 4 - X - 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
  have hmon : (X ^ 4 - X - 1 : (ZMod 2)[X]).Monic := by monicity!
  rw [hmon.irreducible_iff_natDegree']
  refine ⟨fun h ↦ by simp [h] at hdeg, ?_⟩
  intro f g hf hg hfg hmem
  rw [hdeg, Finset.mem_Ioc] at hmem
  have hsum : f.natDegree + g.natDegree = 4 := by rw [← hf.natDegree_mul hg, hfg, hdeg]
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with h1 | h2
  · -- a linear factor gives a root
    obtain ⟨a, ha⟩ : ∃ a, g = X + C a := ⟨_, hg.eq_X_add_C h1⟩
    have hroot : (X ^ 4 - X - 1 : (ZMod 2)[X]).eval (-a) = 0 := by
      rw [← hfg, eval_mul, ha, eval_add, eval_X, eval_C, neg_add_cancel, mul_zero]
    simp only [eval_sub, eval_pow, eval_X, eval_one] at hroot
    clear ha hfg
    revert hroot
    revert a
    decide
  · -- two monic quadratics: compare coefficients
    have hf2 : f.natDegree = 2 := by omega
    have hquad : ∀ q : (ZMod 2)[X], q.Monic → q.natDegree = 2 →
        q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      intro q hq hq2
      conv_lhs => rw [hq.as_sum, hq2]
      simp [Finset.sum_range_succ]
      ring
    have key := hfg
    rw [hquad f hf hf2, hquad g hg h2] at key
    generalize f.coeff 1 = a, f.coeff 0 = b, g.coeff 1 = c, g.coeff 0 = d at key
    have hexp : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
        (X ^ 4 + C (a + c) * X ^ 3 + C (b + a * c + d) * X ^ 2 + C (a * d + b * c) * X +
          C (b * d) : (ZMod 2)[X]) := by
      simp only [map_add, map_mul]
      ring
    rw [hexp] at key
    have k0 := congrArg (coeff · 0) key
    have k1 := congrArg (coeff · 1) key
    have k2 := congrArg (coeff · 2) key
    have k3 := congrArg (coeff · 3) key
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one]
      at k0 k1 k2 k3
    norm_num at k0 k1 k2 k3
    clear key hexp
    revert k0 k1 k2 k3
    revert a b c d
    decide

/-- Exactly two real roots: one in `(-1, 0)`, one in `(1, 2)`, and the remaining quadratic factor
is positive definite. -/
lemma h4_real_roots : (X ^ 4 - X - 1 : ℝ[X]).roots.card = 2 := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 4 - x - 1) := by fun_prop
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Set.Icc (-1 : ℝ) 0, r ^ 4 - r - 1 = 0 :=
    intermediate_value_Icc' (show (-1 : ℝ) ≤ 0 by norm_num) hcont.continuousOn
      ⟨by norm_num, by norm_num⟩
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ Set.Icc (1 : ℝ) 2, u ^ 4 - u - 1 = 0 :=
    intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num) hcont.continuousOn
      ⟨by norm_num, by norm_num⟩
  have hrneg : r < 0 := by
    rcases hr.2.lt_or_eq with h | h
    · exact h
    · subst h; norm_num at hr0
  have hupos : 0 < u := by linarith [hu.1]
  -- Vieta-type relations for the two real roots
  have hs : (r + u) * (r ^ 2 + u ^ 2) = 1 := by
    have h : (r - u) * ((r + u) * (r ^ 2 + u ^ 2) - 1) = 0 := by linear_combination hr0 - hu0
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (by linarith)
    · linarith
  have hP : r * u * (r ^ 2 + r * u + u ^ 2) = -1 := by linear_combination (-1 : ℝ) * hr0 + r * hs
  have hfac : (X - C r) * (X - C u) * (X ^ 2 + C (r + u) * X + C (r ^ 2 + r * u + u ^ 2)) =
      (X ^ 4 - X - 1 : ℝ[X]) := by
    have e1 : (C ((r + u) * (r ^ 2 + u ^ 2)) : ℝ[X]) = 1 := by rw [hs, C_1]
    have e2 : (C (r * u * (r ^ 2 + r * u + u ^ 2)) : ℝ[X]) = -1 := by rw [hP, C_neg, C_1]
    simp only [map_add, map_mul, map_pow] at e1 e2 ⊢
    linear_combination (-X) * e1 + e2
  have hq : (X ^ 2 + C (r + u) * X + C (r ^ 2 + r * u + u ^ 2) : ℝ[X]).roots = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
    have hx' := (mem_roots'.1 hx).2
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx'
    nlinarith [sq_nonneg (2 * x + r + u), sq_nonneg (r + u), mul_neg_of_neg_of_pos hrneg hupos]
  have hne : (X - C r) * (X - C u) * (X ^ 2 + C (r + u) * X + C (r ^ 2 + r * u + u ^ 2)) ≠ 0 := by
    rw [hfac]
    exact (by monicity! : (X ^ 4 - X - 1 : ℝ[X]).Monic).ne_zero
  rw [← hfac, roots_mul hne, roots_mul (left_ne_zero_of_mul hne), roots_X_sub_C, roots_X_sub_C, hq]
  simp

theorem sec6_6c_quartic_proof :
    discr (X ^ 4 - X - 1 : ℤ[X]) = -283 ∧
      Irreducible (X ^ 4 - X - 1 : (ZMod 2)[X]) ∧
      (∀ x : ZMod 7, x ^ 4 - x - 1 = 0 ↔ x = 3) ∧
      (derivative (X ^ 4 - X - 1 : (ZMod 7)[X])).eval 3 ≠ 0 ∧
      (X ^ 4 - X - 1 : ℝ[X]).roots.card = 2 := by
  refine ⟨h4_discr, h4_irreducible_two, by decide, ?_, h4_real_roots⟩
  simp only [derivative_sub, derivative_X_pow, derivative_X, derivative_one, eval_sub, eval_mul,
    eval_C, eval_pow, eval_X, eval_one, sub_zero]
  decide

/-! ## Appendix B -/

/-- The finite check behind `appB1_exponents`, for the vector `![a, b, c, d]`. -/
lemma h4_exponents_vec : ∀ a b c d : ZMod 3,
    (∑ i, (![a, b, c, d] : Fin 4 → ZMod 3) i = 0) →
    (∀ v : ZMod 3, (Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦
        p.1 < p.2 ∧ (![a, b, c, d] : Fin 4 → ZMod 3) p.1 + (![a, b, c, d] : Fin 4 → ZMod 3) p.2 = v)).card = 2) →
    (Finset.univ.filter (fun i ↦ (![a, b, c, d] : Fin 4 → ZMod 3) i = 0)).card = 2 ∧
      (Finset.univ.filter (fun i ↦ (![a, b, c, d] : Fin 4 → ZMod 3) i = 1)).card = 1 ∧
      (Finset.univ.filter (fun i ↦ (![a, b, c, d] : Fin 4 → ZMod 3) i = 2)).card = 1 := by
  decide

theorem appB1_exponents_proof (e : Fin 4 → ZMod 3) (hsum : ∑ i, e i = 0)
    (hpairs : ∀ c : ZMod 3,
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ e p.1 + e p.2 = c)).card = 2) :
    (Finset.univ.filter (fun i ↦ e i = 0)).card = 2 ∧
      (Finset.univ.filter (fun i ↦ e i = 1)).card = 1 ∧
      (Finset.univ.filter (fun i ↦ e i = 2)).card = 1 := by
  have he : e = ![e 0, e 1, e 2, e 3] := by
    ext i
    fin_cases i <;> rfl
  rw [he] at hsum hpairs ⊢
  exact h4_exponents_vec _ _ _ _ hsum hpairs

/-- `(x³ + b)^k` is the expansion of `(x + b)^k` by `x ↦ x³`; the coefficient of `x^{3j}` is
`binom(k, j) b^{k-j}`, and `binom(k, j)` is prime to `p` because `k < p`. -/
theorem appB3_hasse_coefficient_proof (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (b : ZMod p)
    (hb : b ≠ 0) :
    ((X ^ 3 + C b) ^ ((p - 1) / 2) : (ZMod p)[X]).coeff (p - 1) ≠ 0 := by
  have hpr : p.Prime := Fact.out
  have h3 : 3 ∣ p - 1 := by omega
  have hexp : ((X ^ 3 + C b) ^ ((p - 1) / 2) : (ZMod p)[X]) =
      expand (ZMod p) 3 ((X + C b) ^ ((p - 1) / 2)) := by
    rw [map_pow, map_add, expand_X, expand_C]
  rw [hexp, coeff_expand (by norm_num), coeff_X_add_C_pow]
  simp only [h3, ↓reduceIte]
  refine mul_ne_zero (pow_ne_zero _ hb) ?_
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hfact := Nat.choose_mul_factorial_mul_factorial
    (show (p - 1) / 3 ≤ (p - 1) / 2 by omega)
  have h2 : p ∣ ((p - 1) / 2).factorial := by
    rw [← hfact]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hdvd _) _
  have := (Nat.Prime.dvd_factorial hpr).1 h2
  omega

/-- With `M = [[a, b], [c, d]]`: `tr M - 1 - det M = b c - (a - 1)(d - 1)`, and both products are
divisible by four. -/
theorem appB4_trace_det_proof (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : ∀ i j, (2 : ℤ) ∣ M i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) :
    (4 : ℤ) ∣ M.trace - (1 + M.det) := by
  obtain ⟨a, ha⟩ := hM 0 0
  obtain ⟨b, hb⟩ := hM 0 1
  obtain ⟨c, hc⟩ := hM 1 0
  obtain ⟨d, hd⟩ := hM 1 1
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero] at ha hb hc hd
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  refine ⟨b * c - a * d, ?_⟩
  linear_combination (-(M 1 1 - 1)) * ha + (-2 * a) * hd + (M 1 0) * hb + (2 * b) * hc

/-- The curve `y² = x³ - x + 11` modulo eleven: a finite check. -/
theorem appB5_curve_eleven_proof :
    (Finset.univ.filter (fun x : ZMod 11 ↦ x ^ 3 - x + 11 = 0)).card = 3 ∧
      (Finset.univ.filter (fun p : ZMod 11 × ZMod 11 ↦ p.2 ^ 2 = p.1 ^ 3 - p.1 + 11)).card = 11 := by
  decide

end SFSK
