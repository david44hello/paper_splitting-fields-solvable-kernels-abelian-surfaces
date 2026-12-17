-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Quadratic and exchanging-quartic field identities

The algebraic identities behind the quadratic and quartic splitting fields: a quadratic root generates
the same field as a square root of the discriminant, and the roots `±α, ±β` (with `αβ = q`) of
`X⁴ - a X² + q²` generate the same field as `α + β` and `α - β`, whose squares are `a ± 2q`.
-/

@[expose] public section

open Polynomial

namespace SFSK

/-- If `2 ≠ 0` in the base field then `2 ≠ 0` in any extension field. -/
theorem h3_two_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L] (hK : (2 : K) ≠ 0) :
    (2 : L) ≠ 0 := by
  have h := (map_ne_zero (algebraMap K L)).mpr hK
  rwa [map_ofNat] at h

/-- Halving in an intermediate field: if `u, v ∈ S` and `u + v = 2 x` with `2 ≠ 0`, then `x ∈ S`. -/
theorem h3_mem_of_add_eq_two_mul {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : IntermediateField K L} (h2 : (2 : L) ≠ 0) {x u v : L} (hu : u ∈ S) (hv : v ∈ S)
    (h : u + v = 2 * x) : x ∈ S := by
  have hx : x = (2 : L)⁻¹ * (u + v) := by
    rw [h, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rw [hx]
  exact mul_mem (inv_mem (ofNat_mem _ 2)) (add_mem hu hv)

theorem sec5_1c_exchanging_quartic_proof {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hK : (2 : K) ≠ 0) (a q : K) (α β : L)
    (hprod : α * β = algebraMap K L q) (hsum : α ^ 2 + β ^ 2 = algebraMap K L a) :
    (X ^ 4 - C (algebraMap K L a) * X ^ 2 + C (algebraMap K L q) ^ 2 : L[X]) =
        (X - C α) * (X + C α) * (X - C β) * (X + C β) ∧
      (α + β) ^ 2 = algebraMap K L (a + 2 * q) ∧
      (α - β) ^ 2 = algebraMap K L (a - 2 * q) ∧
      IntermediateField.adjoin K {α, -α, β, -β} = IntermediateField.adjoin K {α + β, α - β} ∧
      (X - C (α ^ 2)) * (X - C ((-α) ^ 2)) * (X - C (β ^ 2)) * (X - C ((-β) ^ 2)) =
        (X ^ 2 - C (algebraMap K L a) * X + C (algebraMap K L q) ^ 2) ^ 2 := by
  have h2 : (2 : L) ≠ 0 := h3_two_ne_zero hK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the quartic is `(X² - α²)(X² - β²)`
    rw [← hsum, ← hprod, map_add, map_mul, map_pow, map_pow]
    ring
  · rw [map_add, map_mul, map_ofNat, ← hsum, ← hprod]
    ring
  · rw [map_sub, map_mul, map_ofNat, ← hsum, ← hprod]
    ring
  · apply le_antisymm
    · -- `α = ((α + β) + (α - β)) / 2` and `β = ((α + β) - (α - β)) / 2`
      have hs : α + β ∈ IntermediateField.adjoin K {α + β, α - β} :=
        IntermediateField.subset_adjoin K _ (by simp)
      have hd : α - β ∈ IntermediateField.adjoin K {α + β, α - β} :=
        IntermediateField.subset_adjoin K _ (by simp)
      have hα : α ∈ IntermediateField.adjoin K {α + β, α - β} :=
        h3_mem_of_add_eq_two_mul h2 hs hd (by ring)
      have hβ : β ∈ IntermediateField.adjoin K {α + β, α - β} :=
        h3_mem_of_add_eq_two_mul h2 hs (neg_mem hd) (by ring)
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hα
      · exact neg_mem hα
      · exact hβ
      · exact neg_mem hβ
    · have hα : α ∈ IntermediateField.adjoin K {α, -α, β, -β} :=
        IntermediateField.subset_adjoin K _ (by simp)
      have hβ : β ∈ IntermediateField.adjoin K {α, -α, β, -β} :=
        IntermediateField.subset_adjoin K _ (by simp)
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact add_mem hα hβ
      · exact sub_mem hα hβ
  · -- both sides are `((X - α²)(X - β²))²`
    rw [← hsum, ← hprod]
    simp only [map_add, map_mul, map_pow, map_neg]
    ring

theorem sec5_1b_quadratic_radicand_proof {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hK : (2 : K) ≠ 0) (a q : K) (ρ : L)
    (hρ : ρ ^ 2 - algebraMap K L a * ρ + algebraMap K L q = 0) :
    (2 * ρ - algebraMap K L a) ^ 2 = algebraMap K L (a ^ 2 - 4 * q) ∧
      IntermediateField.adjoin K {ρ} = IntermediateField.adjoin K {2 * ρ - algebraMap K L a} := by
  have h2 : (2 : L) ≠ 0 := h3_two_ne_zero hK
  refine ⟨?_, ?_⟩
  · -- `(2ρ - a)² - (a² - 4q) = 4 (ρ² - aρ + q)`
    rw [map_sub, map_pow, map_mul, map_ofNat]
    linear_combination 4 * hρ
  · apply le_antisymm
    · -- `ρ = ((2ρ - a) + a) / 2`
      rw [IntermediateField.adjoin_simple_le_iff]
      have hm : 2 * ρ - algebraMap K L a ∈ IntermediateField.adjoin K {2 * ρ - algebraMap K L a} :=
        IntermediateField.mem_adjoin_simple_self K _
      have ha : algebraMap K L a ∈ IntermediateField.adjoin K {2 * ρ - algebraMap K L a} :=
        IntermediateField.algebraMap_mem _ a
      exact h3_mem_of_add_eq_two_mul h2 hm ha (by ring)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hρm : ρ ∈ IntermediateField.adjoin K {ρ} := IntermediateField.mem_adjoin_simple_self K ρ
      exact sub_mem (mul_mem (ofNat_mem _ 2) hρm) (IntermediateField.algebraMap_mem _ a)

end SFSK
