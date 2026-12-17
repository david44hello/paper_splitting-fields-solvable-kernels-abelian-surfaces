-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Proofs.Kummer
public import SFSK.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Simultaneous splitting by radicals for both component types. -/

@[expose] public section
namespace SFSK
open IntermediateField Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem half_mem (L : IntermediateField K E) {x : E} (h : x ∈ L) : x / 2 ∈ L :=
  L.div_mem h (by rw [← one_add_one_eq_two]; exact L.add_mem L.one_mem L.one_mem)

private theorem twice_mem (L : IntermediateField K E) {x : E} (h : x ∈ L) : 2 * x ∈ L := by
  rw [two_mul]
  exact L.add_mem h h

private theorem square_mem_iff (L : IntermediateField K E) (a b : E) (h : a^2 = b^2) :
    a ∈ L ↔ b ∈ L := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he <;> simp [he]

variable [CharZero E]

private theorem ordered_roots (L : IntermediateField K E) (u q x : E)
    (hu : u ∈ L) (hx : x^2 = u^2 - 4*q) :
    (∀ z : E, z^2 - u*z + q = 0 → z ∈ L) ↔ x ∈ L := by
  constructor
  · intro h
    have hr := h ((x+u)/2) (by linear_combination hx / 4)
    rw [show x = 2 * ((x+u)/2) - u by ring]
    exact L.sub_mem (twice_mem L hr) hu
  · intro h z hz
    have he : (2*z-u)^2 = x^2 := by rw [hx]; linear_combination 4 * hz
    have hm := (square_mem_iff L _ _ he).mpr h
    rw [show z = (2*z-u+u)/2 by ring]
    exact half_mem L (L.add_mem hm hu)

private theorem exchanging_roots (L : IntermediateField K E) (a q x y : E)
    (hx : x^2 = a + 2*q) (hy : y^2 = a - 2*q) :
    (∀ z : E, z^4 - a*z^2 + q^2 = 0 → z ∈ L) ↔ x ∈ L ∧ y ∈ L := by
  have fac (z : E) : ((2*z)^2 - (x+y)^2) * ((2*z)^2 - (x-y)^2) =
      16 * (z^4 - a*z^2 + q^2) := by
    calc
      _ = (4*z^2-x^2-y^2)^2 - 4*x^2*y^2 := by ring
      _ = _ := by rw [hx, hy]; ring
  have crit (z : E) : z^4 - a*z^2 + q^2 = 0 ↔
      (2*z)^2 = (x+y)^2 ∨ (2*z)^2 = (x-y)^2 := by
    have hn : (16 : E) ≠ 0 := by norm_num
    rw [← mul_eq_zero_iff_left hn, ← fac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · intro h
    have hp := h ((x+y)/2) ((crit _).mpr (.inl (by ring)))
    have hm := h ((x-y)/2) ((crit _).mpr (.inr (by ring)))
    constructor
    · rw [show x = (x+y)/2 + (x-y)/2 by ring]
      exact L.add_mem hp hm
    · rw [show y = (x+y)/2 - (x-y)/2 by ring]
      exact L.sub_mem hp hm
  · rintro ⟨h₁, h₂⟩ z hz
    have hm : 2*z ∈ L := by
      rcases (crit z).mp hz with he | he
      · exact (square_mem_iff L _ _ he).mpr (L.add_mem h₁ h₂)
      · exact (square_mem_iff L _ _ he).mpr (L.sub_mem h₁ h₂)
    rw [show z = (2*z)/2 by ring]
    exact half_mem L hm

/-- A field contains the roots of the quartic precisely when it contains
the two indicated radicals. This also covers repeated roots. -/
theorem component_roots (L : IntermediateField K E) (p : Component K) (x : Bool → E)
    (hx : ∀ j, x j ^ 2 = algebraMap K E (p.radicand j)) :
    (∀ z : E, aeval z p.poly = 0 → z ∈ L) ↔ ∀ j, x j ∈ L := by
  have hx₀ := hx false
  have hx₁ := hx true
  cases p with
  | ordered u v q =>
    simp only [Component.radicand, map_sub, map_mul, map_pow, map_ofNat] at hx₀ hx₁
    simp only [Component.poly, map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C,
      mul_eq_zero, or_imp, forall_and, Bool.forall_bool]
    rw [ordered_roots L _ _ _ (L.algebraMap_mem u) hx₀,
      ordered_roots L _ _ _ (L.algebraMap_mem v) hx₁]
  | exchanging a q =>
    simp only [Component.radicand, map_add, map_sub, map_mul, map_ofNat] at hx₀ hx₁
    simp only [Component.poly, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Bool.forall_bool]
    exact exchanging_roots L _ _ _ _ hx₀ hx₁

theorem splitting_degree_proof (r : ℕ) (p : Fin r → Component K) (x : Fin r × Bool → E)
    (hx : ∀ i, x i ^ 2 = algebraMap K E ((p i.1).radicand i.2))
    (hind : ∀ t : Finset (Fin r × Bool), t.Nonempty →
      ¬ IsSquare (∏ i ∈ t, (p i.1).radicand i.2)) :
    Module.finrank K (adjoin K {z : E | ∃ i, aeval z (p i).poly = 0}) = 4 ^ r := by
  have he : adjoin K {z : E | ∃ i, aeval z (p i).poly = 0} = adjoin K (Set.range x) := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro z ⟨i, hi⟩
      exact (component_roots _ (p i) (fun j => x (i, j)) (fun j => hx (i, j))).mpr
        (fun j => subset_adjoin K _ (Set.mem_range_self (i, j))) z hi
    · apply adjoin_le_iff.mpr
      rintro z ⟨⟨i, j⟩, rfl⟩
      exact (component_roots _ (p i) (fun j => x (i, j)) (fun j => hx (i, j))).mp
        (fun w hw => subset_adjoin K _ (show ∃ i, aeval w (p i).poly = 0 from ⟨i, hw⟩)) j
  rw [he, degree_of_independent two_ne_zero (fun i : Fin r × Bool => (p i.1).radicand i.2) x hx hind,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm r, pow_mul]
  rfl

/-- The degree of the simultaneous splitting field inside an algebraically
closed overfield, allowing an arbitrary mixture of the two shapes. -/
theorem thmC_simultaneous_splitting_proof {K : Type*} [Field K] (E : Type*) [Field E] [Algebra K E]
    [CharZero E] [IsAlgClosed E] (r : ℕ) (p : Fin r → Component K)
    (hind : ∀ t : Finset (Fin r × Bool), t.Nonempty →
      ¬ IsSquare (∏ i ∈ t, (p i.1).radicand i.2)) :
    Module.finrank K
      (IntermediateField.adjoin K {z : E | ∃ i, Polynomial.aeval z (p i).poly = 0}) = 4 ^ r := by
  choose x hx using fun i : Fin r × Bool =>
    IsAlgClosed.exists_pow_nat_eq (algebraMap K E ((p i.1).radicand i.2)) zero_lt_two
  exact splitting_degree_proof r p x hx hind

end SFSK
