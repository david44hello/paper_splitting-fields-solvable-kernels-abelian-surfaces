-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Integer vectors, Fourier coefficients, phases and the path form

Proofs of the elementary claims of §7 and Appendix A.
-/

@[expose] public section

namespace SFSK

/-! ### Fourier coefficients of the odd indicator on `ℤ/2^k` -/

/-- Split a sum over `range (2h)` into even and odd indices. -/
theorem h7_sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (h : ℕ) :
    ∑ j ∈ Finset.range (2 * h), g j = ∑ l ∈ Finset.range h, (g (2 * l) + g (2 * l + 1)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    abel

/-- A geometric sum of an `h`-th root of unity different from one vanishes. -/
theorem h7_geom_sum_zero {w : ℂ} {h : ℕ} (hw : w ^ h = 1) (hw1 : w ≠ 1) :
    ∑ l ∈ Finset.range h, w ^ l = 0 := by
  have h1 := geom_sum_mul w h
  rw [hw, sub_self] at h1
  exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hw1)

theorem sec7_4c_fourier_coefficients_proof (k : ℕ) (hk : 1 ≤ k) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ (2 ^ k)) (i : ℕ) (hi : i < 2 ^ k) :
    (1 / (2 ^ k : ℂ)) * ∑ j ∈ Finset.range (2 ^ k), (if Odd j then (2 : ℂ) else 0) * ζ ^ (i * j) =
      if i = 0 then 1 else if i = 2 ^ (k - 1) then -1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hd : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  -- only odd `j = 2l + 1` contribute: `ζ^{ij} = ζ^i (ζ^{2i})^l`
  have hsum : ∑ j ∈ Finset.range (2 ^ (m + 1)), (if Odd j then (2 : ℂ) else 0) * ζ ^ (i * j) =
      2 * ζ ^ i * ∑ l ∈ Finset.range (2 ^ m), (ζ ^ (2 * i)) ^ l := by
    rw [hd, h7_sum_range_two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have h1 : ¬ Odd (2 * l) := Nat.not_odd_iff_even.mpr (even_two_mul l)
    rw [ite_eq_right h1, ite_eq_left (odd_two_mul_add_one l), zero_mul, zero_add, ← pow_mul,
      mul_assoc, ← pow_add]
    congr 2
    ring
  have hpow : (2 : ℂ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  have hne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hsum]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [pow_zero, mul_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ite_true]
    rw [hpow]
    push_cast
    field_simp
  rw [ite_eq_right hi0]
  by_cases hih : i = 2 ^ m
  · subst hih
    rw [ite_eq_left rfl]
    have hone : ζ ^ (2 * 2 ^ m) = 1 := by rw [← hd]; exact hζ.pow_eq_one
    have hneg : ζ ^ 2 ^ m = -1 := by
      have hprim : IsPrimitiveRoot (ζ ^ 2 ^ m) 2 :=
        hζ.pow (by positivity) (by rw [hd, mul_comm])
      exact hprim.eq_neg_one_of_two_right
    rw [hone, hneg]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hpow]
    push_cast
    field_simp
  · rw [ite_eq_right hih]
    have hw1 : ζ ^ (2 * i) ≠ 1 := by
      intro h1
      rw [hζ.pow_eq_one_iff_dvd, hd, Nat.mul_dvd_mul_iff_left two_pos] at h1
      obtain ⟨c, hc⟩ := h1
      rcases c with _ | _ | c
      · exact hi0 (by simpa using hc)
      · exact hih (by simpa using hc)
      · have : 2 ^ m * 2 ≤ i := by rw [hc]; exact Nat.mul_le_mul_left _ (by omega)
        omega
    have hwh : (ζ ^ (2 * i)) ^ 2 ^ m = 1 := by
      rw [← pow_mul, show 2 * i * 2 ^ m = 2 ^ (m + 1) * i by rw [hd]; ring, pow_mul,
        hζ.pow_eq_one, one_pow]
    rw [h7_geom_sum_zero hwh hw1, mul_zero, mul_zero]

/-! ### Integer vectors with sum zero -/

/-- `∑ nᵢ² ≡ ∑ nᵢ (mod 2)`, so the squared norm of a sum-zero vector is even. -/
theorem h7_two_dvd_sum_sq {ι : Type*} (s : Finset ι) (n : ι → ℤ) (hsum : ∑ i ∈ s, n i = 0) :
    (2 : ℤ) ∣ ∑ i ∈ s, n i ^ 2 := by
  have h1 : ∑ i ∈ s, n i ^ 2 = ∑ i ∈ s, n i * (n i - 1) + ∑ i ∈ s, n i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, hsum, add_zero]
  exact Finset.dvd_sum (fun i _ => (Int.even_mul_pred_self (n i)).two_dvd)

/-- In `ZMod d` with `d` odd, `-a = a` forces `a = 0`. -/
theorem h7_neg_eq_self {d : ℕ} (hd : Odd d) (a : ZMod d) (ha : -a = a) : a = 0 := by
  obtain ⟨m, hm⟩ := hd
  have h1 : ((2 * m + 1 : ℕ) : ZMod d) = 0 := by rw [← hm]; exact ZMod.natCast_self d
  push_cast at h1
  linear_combination a * h1 + (m : ZMod d) * ha

theorem sec7_4b_odd_vector_proof (d : ℕ) [NeZero d] (hd : Odd d) (n : ZMod d → ℤ)
    (hsum : ∑ i, n i = 0) (hsym : ∀ i, n (-i) = n i) (hne : n ≠ 0) : 4 ≤ ∑ i, n i ^ 2 := by
  have hS2 := h7_two_dvd_sum_sq Finset.univ n hsum
  -- a nonzero coordinate away from `0`
  obtain ⟨a, ha0, hna⟩ : ∃ a, a ≠ 0 ∧ n a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    have h0 : n 0 = 0 := by
      rw [Fintype.sum_eq_single 0 (fun b hb => hcon b hb)] at hsum
      exact hsum
    funext b
    by_cases hb : b = 0
    · subst hb; exact h0
    · exact hcon b hb
  have hneg_a : -a ≠ a := fun h => ha0 (h7_neg_eq_self hd a h)
  -- the pair `{a, -a}` contributes `2 n_a ≠ 0` to the sum, so a third coordinate is nonzero
  obtain ⟨b, hb1, hb2, hnb⟩ : ∃ b, b ≠ a ∧ b ≠ -a ∧ n b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h2 := Fintype.sum_eq_add a (-a) hneg_a.symm (fun c hc => hcon c hc.1 hc.2)
    rw [hsum, hsym] at h2
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, -a, b} : Finset _))
    (fun i _ _ => sq_nonneg (n i))
  have hm1 : a ∉ ({-a, b} : Finset (ZMod d)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hneg_a.symm, hb1.symm⟩
  have hm2 : -a ∉ ({b} : Finset (ZMod d)) := by
    rw [Finset.mem_singleton]
    exact hb2.symm
  rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton, hsym] at hle
  have h3 : n a ^ 2 ≠ 0 := pow_ne_zero 2 hna
  have h4 : n b ^ 2 ≠ 0 := pow_ne_zero 2 hnb
  have h5 := sq_nonneg (n a)
  have h6 := sq_nonneg (n b)
  obtain ⟨r, hr⟩ := hS2
  omega

theorem sec7_integer_vectors_proof :
    (∀ (ι : Type) [Fintype ι] (n : ι → ℤ), ∑ i, n i = 0 → n ≠ 0 → 2 ≤ ∑ i, n i ^ 2) ∧
      (∀ n : Fin 3 → ℤ, n 1 = n 2 → n 0 = -2 * n 1 → n ≠ 0 → 6 ≤ ∑ i, n i ^ 2) := by
  refine ⟨fun ι _ n hsum hne => ?_, fun n h12 h0 hne => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hle : n i ^ 2 ≤ ∑ j, n j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i)
    have h1 : n i ^ 2 ≠ 0 := pow_ne_zero 2 hi
    have h2 := sq_nonneg (n i)
    obtain ⟨r, hr⟩ := h7_two_dvd_sum_sq Finset.univ n hsum
    omega
  · have hn1 : n 1 ≠ 0 := by
      intro h1
      apply hne
      funext j
      fin_cases j <;> simp [h0, ← h12, h1]
    rw [Fin.sum_univ_three, h0, ← h12]
    have h2 : 0 < n 1 ^ 2 := by positivity
    nlinarith

/-! ### The totient bound -/

theorem sec7_4b_totient_proof (d : ℕ) (hd0 : 0 < d) (heven : Even d)
    (hd : ¬ ∃ k : ℕ, d = 2 ^ k) : 2 * Nat.totient d < d := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd0.ne'
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      rw [pow_zero, one_mul] at heven
      exact absurd heven (Nat.not_even_iff_odd.mpr hm)
    · exact hk
  have hm1 : 1 < m := by
    obtain ⟨c, rfl⟩ := hm
    rcases Nat.eq_zero_or_pos c with hc0 | hc
    · subst hc0
      exact absurd ⟨k, by simp⟩ hd
    · omega
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm)
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two hk]
  have hlt := Nat.totient_lt m hm1
  have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < 2 ^ k := by positivity
  calc 2 * (2 ^ (k - 1) * (2 - 1) * Nat.totient m) = 2 ^ k * Nat.totient m := by
        rw [← h2k]; ring
    _ < 2 ^ k * m := Nat.mul_lt_mul_of_pos_left hlt hpos

/-! ### The direction bound -/

theorem sec7_1a_direction_bound_proof (s : ℂ) (hs : ‖s‖ = 1) (r : ℝ) (hr : |r| ≤ 2) (φ : ℝ) :
    (Complex.exp (-(φ : ℂ) * Complex.I) * (s * r)).re ^ 2 ≤
      2 + 2 * (Complex.exp (-(2 * φ : ℂ) * Complex.I) * s ^ 2).re := by
  have he2 : Complex.exp (-(2 * φ : ℂ) * Complex.I) = Complex.exp (-(φ : ℂ) * Complex.I) ^ 2 := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have hen : ‖Complex.exp (-(φ : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  -- `v = e^{-iφ} s` is a unit complex number; the bound reads `r² Re(v)² ≤ 4 Re(v)²`
  obtain ⟨v, hv⟩ : ∃ v, v = Complex.exp (-(φ : ℂ) * Complex.I) * s := ⟨_, rfl⟩
  have hvn : ‖v‖ = 1 := by rw [hv, norm_mul, hen, hs, one_mul]
  have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
    have h := Complex.sq_norm v
    rw [hvn, Complex.normSq_apply] at h
    nlinarith
  rw [he2, show Complex.exp (-(φ : ℂ) * Complex.I) ^ 2 * s ^ 2 = v ^ 2 by rw [hv]; ring,
    ← mul_assoc, ← hv]
  have hre1 : (v * (r : ℂ)).re = v.re * r := by simp
  have hre2 : (v ^ 2).re = v.re ^ 2 - v.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  rw [hre1, hre2]
  have hr2 : r ^ 2 ≤ 4 := by nlinarith [abs_le.mp hr]
  nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg v.re)]

/-! ### Appendix A.1: the phase map -/

/-- `e^w / conj(e^w) = e^{2 i Im w}`. -/
theorem h7_phase (z : ℂ) :
    Complex.exp z / (starRingEnd ℂ) (Complex.exp z) = Complex.exp (2 * z.im * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_sub, Complex.sub_conj]
  push_cast
  ring_nf

/-- `|e^{2ia} - e^{2ib}| ≤ 2|a - b|`. -/
theorem h7_phase_lipschitz (a b : ℝ) :
    ‖Complex.exp (2 * (a : ℂ) * Complex.I) - Complex.exp (2 * (b : ℂ) * Complex.I)‖ ≤
      2 * |a - b| := by
  have e : Complex.exp (2 * (a : ℂ) * Complex.I) - Complex.exp (2 * (b : ℂ) * Complex.I) =
      Complex.exp (((2 * b : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((2 * (a - b) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2 <;> push_cast <;> ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc _ ≤ ‖(2 * (a - b) : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * |a - b| := by rw [Real.norm_eq_abs, abs_mul, abs_two]

theorem appA1_phase_proof (w w' : ℂ) :
    Complex.exp w / (starRingEnd ℂ) (Complex.exp w) = Complex.exp (2 * w.im * Complex.I) ∧
      ‖Complex.exp w / (starRingEnd ℂ) (Complex.exp w) -
          Complex.exp w' / (starRingEnd ℂ) (Complex.exp w')‖ ≤ 2 * ‖w - w'‖ := by
  refine ⟨h7_phase w, ?_⟩
  rw [h7_phase, h7_phase]
  have him : |w.im - w'.im| ≤ ‖w - w'‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  calc _ ≤ 2 * |w.im - w'.im| := h7_phase_lipschitz w.im w'.im
    _ ≤ 2 * ‖w - w'‖ := by linarith

/-! ### Appendix A.2: the path form -/

theorem appA2_path_form_proof (s : ℕ) (x : Fin (s + 1) → ℝ) :
    (∑ i, x i ^ 2) + ∑ i : Fin s, x i.castSucc * x i.succ =
        (1 / 2) * (x 0 ^ 2 + x (Fin.last s) ^ 2 + ∑ i : Fin s, (x i.castSucc + x i.succ) ^ 2) ∧
      (x ≠ 0 → 0 < (∑ i, x i ^ 2) + ∑ i : Fin s, x i.castSucc * x i.succ) := by
  have h1 := Fin.sum_univ_castSucc (fun i => x i ^ 2)
  have h2 := Fin.sum_univ_succ (fun i => x i ^ 2)
  have h3 : ∑ i : Fin s, (x i.castSucc + x i.succ) ^ 2 =
      ∑ i : Fin s, x i.castSucc ^ 2 + ∑ i : Fin s, x i.succ ^ 2 +
        2 * ∑ i : Fin s, x i.castSucc * x i.succ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hid : (∑ i, x i ^ 2) + ∑ i : Fin s, x i.castSucc * x i.succ =
      (1 / 2) * (x 0 ^ 2 + x (Fin.last s) ^ 2 + ∑ i : Fin s, (x i.castSucc + x i.succ) ^ 2) := by
    rw [h3]
    linarith
  refine ⟨hid, fun hx => ?_⟩
  rw [hid]
  have hnn : 0 ≤ ∑ i : Fin s, (x i.castSucc + x i.succ) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_contra hle
  push Not at hle
  have hx0' : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last s))]
  have hx0 : x 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hx0'
  have hsum0 : ∑ i : Fin s, (x i.castSucc + x i.succ) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last s))]
  have hpairs : ∀ i : Fin s, x i.castSucc + x i.succ = 0 := by
    intro i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0 i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  -- `x₀ = 0` and `x_{i+1} = -x_i` force `x = 0`
  have hall : ∀ (n : ℕ) (hn : n < s + 1), x ⟨n, hn⟩ = 0 := by
    intro n
    induction n with
    | zero => intro hn; simpa using hx0
    | succ n ih =>
      intro hn
      have h := hpairs ⟨n, by omega⟩
      rw [Fin.castSucc_mk, Fin.succ_mk] at h
      have e1 : x ⟨n, by omega⟩ = 0 := ih (by omega)
      rw [e1, zero_add] at h
      exact h
  apply hx
  funext j
  exact hall j.1 j.2

end SFSK
