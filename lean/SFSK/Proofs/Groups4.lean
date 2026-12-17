-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Index

/-!
# Concrete permutation groups

Finite computations in `S₄` and in the wreath product `S₄ ≀ C₂` acting on `Fin 2 × Fin 4`.
-/

@[expose] public section

namespace SFSK

open Equiv Equiv.Perm
open scoped commutatorElement

/-! ### Splitting groups -/

theorem sec5_1_splitting_groups_proof :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) ↦
        σ * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * σ)).card = 8 ∧
      (∀ i j : Fin 4, ∃ σ : Equiv.Perm (Fin 4),
        σ * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * σ ∧ σ i = j) ∧
      (∀ σ ∈ ({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} :
          Finset (Equiv.Perm (Fin 4))), ∀ i : Fin 4, (σ i).val / 2 = i.val / 2) ∧
      (∀ i j : Fin 4, i.val / 2 = j.val / 2 → ∃ σ ∈ ({1, Equiv.swap 0 1, Equiv.swap 2 3,
          Equiv.swap 0 1 * Equiv.swap 2 3} : Finset (Equiv.Perm (Fin 4))), σ i = j) ∧
      (∀ i j : Fin 4, ∃ σ ∈ ({1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
          Equiv.swap 0 3 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 4))), σ i = j) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ### The transposition obstruction -/

/-- A subnormal subgroup of `S₄` containing a transposition is everything: otherwise it lies in a
proper normal subgroup, which would contain every transposition. -/
theorem h1_subnormalClosure_swap : subnormalClosure ⊤ (Equiv.swap (0 : Fin 4) 1) = ⊤ := by
  unfold subnormalClosure
  rw [sInf_eq_top]
  rintro K ⟨-, hK, hsub⟩
  have hKs : K.IsSubnormal := Subgroup.IsSubnormal.trans le_top hsub Subgroup.IsSubnormal.top
  by_contra hne
  obtain ⟨N, hN, hKN, hNtop⟩ := hKs.exists_normal_and_le_and_lt_top_of_ne hne
  apply hNtop.ne
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨a, b, hab, rfl⟩
  obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap (by decide : (0 : Fin 4) ≠ 1) hab)
  rw [← hc]
  exact hN.conj_mem _ (hKN hK) c

/-- The commutator subgroup of `S₄` is `A₄`: it lies in `A₄`, and it is a normal subgroup
containing a three-cycle, hence all three-cycles. -/
theorem h1_commutator : ⁅(⊤ : Subgroup (Equiv.Perm (Fin 4))), ⊤⁆ = alternatingGroup (Fin 4) := by
  rw [← _root_.commutator_def]
  apply le_antisymm alternatingGroup.commutator_perm_le
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  have hc : IsThreeCycle (Equiv.swap (2 : Fin 4) 0 * Equiv.swap 2 1) :=
    isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hconj : IsConj (Equiv.swap (2 : Fin 4) 0 * Equiv.swap 2 1) σ := by
    rw [isConj_iff_cycleType_eq]
    unfold IsThreeCycle at hc hσ
    rw [hc, hσ]
  obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
  have hmem : Equiv.swap (2 : Fin 4) 0 * Equiv.swap 2 1 ∈ commutator (Equiv.Perm (Fin 4)) := by
    have hcomm : Equiv.swap (2 : Fin 4) 0 * Equiv.swap 2 1 =
        ⁅Equiv.swap (0 : Fin 4) 1, Equiv.swap 1 2⁆ := by decide
    rw [hcomm, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hnorm : (commutator (Equiv.Perm (Fin 4))).Normal := by
    rw [_root_.commutator_def]; infer_instance
  exact hnorm.conj_mem _ hmem g

/-- A four-cycle of `S₄` moves every point: its support has `4` elements. -/
theorem h1_fourCycle_no_fixed (r : Equiv.Perm (Fin 4)) (hr : r.cycleType = {4}) :
    (Finset.univ.filter (fun i ↦ r i = i)).card = 0 := by
  have hsupp : r.support.card = 4 := by
    rw [← Equiv.Perm.sum_cycleType, hr]; rfl
  have huniv : r.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact Equiv.Perm.mem_support.mp (huniv ▸ Finset.mem_univ i)

theorem sec6_3c_transposition_obstruction_proof :
    subnormalClosure ⊤ (Equiv.swap (0 : Fin 4) 1) = ⊤ ∧
      ⁅(⊤ : Subgroup (Equiv.Perm (Fin 4))), ⊤⁆ = alternatingGroup (Fin 4) ∧
      (∃ v ∈ alternatingGroup (Fin 4), v ≠ 1 ∧ v * Equiv.swap 0 1 = Equiv.swap 0 1 * v) ∧
      (∃ g ∈ alternatingGroup (Fin 4), (Equiv.swap 0 1 * g).cycleType = {4}) ∧
      (Finset.univ.filter (fun i : Fin 4 ↦ Equiv.swap (0 : Fin 4) 1 i = i)).card = 2 ∧
      ∀ r : Equiv.Perm (Fin 4), r.cycleType = {4} →
        (Finset.univ.filter (fun i ↦ r i = i)).card = 0 := by
  refine ⟨h1_subnormalClosure_swap, h1_commutator, ?_, ?_, by decide, h1_fourCycle_no_fixed⟩
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ?_, by decide, by decide⟩
    rw [mem_alternatingGroup]; decide
  · refine ⟨Equiv.swap 0 1 * finRotate 4, ?_, ?_⟩
    · rw [mem_alternatingGroup]; decide
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      exact cycleType_finRotate (n := 2)

/-! ### The group of the quartic -/

/-- A four-cycle has order four and a three-cycle order three. -/
theorem h1_orderOf_of_cycleType (g : Equiv.Perm (Fin 4)) (n : ℕ) (hg : g.cycleType = {n}) :
    orderOf g = n := by
  rw [← Equiv.Perm.lcm_cycleType, hg]; simp

theorem h1_card_perm4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl

/-- A subgroup of `S₄` containing a four-cycle and a three-cycle has order divisible by `12`, so it
has index at most two; index two would make it `A₄`, which has no four-cycle. -/
theorem h1_four_three (K : Subgroup (Equiv.Perm (Fin 4))) (hg : ∃ g ∈ K, g.cycleType = {4})
    (hh : ∃ h ∈ K, h.cycleType = {3}) : K = ⊤ := by
  obtain ⟨g, hgK, hg⟩ := hg
  obtain ⟨h, hhK, hh⟩ := hh
  have d4 : 4 ∣ Nat.card K := by
    have := K.orderOf_dvd_natCard hgK
    rwa [h1_orderOf_of_cycleType g 4 hg] at this
  have d3 : 3 ∣ Nat.card K := by
    have := K.orderOf_dvd_natCard hhK
    rwa [h1_orderOf_of_cycleType h 3 hh] at this
  have d12 : 12 ∣ Nat.card K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 d3
  have hidx : Nat.card K * K.index = 24 := h1_card_perm4 ▸ K.card_mul_index
  obtain ⟨k, hk⟩ := d12
  rw [hk] at hidx
  have hk12 : k * K.index = 2 := by nlinarith
  have hle : K.index ≤ 2 := Nat.le_of_dvd (by norm_num) (Dvd.intro_left k hk12)
  have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  obtain h2 | h1 : K.index = 2 ∨ K.index = 1 := by omega
  · exfalso
    have hA := Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2
    have hsign : Equiv.Perm.sign g = 1 := mem_alternatingGroup.mp (hA ▸ hgK)
    rw [Equiv.Perm.sign_of_cycleType, hg] at hsign
    exact absurd hsign (by decide)
  · exact Subgroup.index_eq_one.mp h1

/-- Elements of `A₄` are the identity, the three double transpositions, or of order three. -/
theorem h1_alt_cases :
    ∀ g : Equiv.Perm (Fin 4),
      (g = 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ g = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
          g = Equiv.swap 0 3 * Equiv.swap 1 2) ∨
        Equiv.Perm.sign g ≠ 1 ∨ (g ^ 3 = 1 ∧ g ≠ 1) := by
  decide

/-- Squares in `S₄`: either the square is in the Klein four group, or the element has order three. -/
theorem h1_sq_cases :
    ∀ g : Equiv.Perm (Fin 4),
      (g ^ 2 = 1 ∨ g ^ 2 = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
          g ^ 2 = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ g ^ 2 = Equiv.swap 0 3 * Equiv.swap 1 2) ∨
        (g ^ 3 = 1 ∧ g ≠ 1) := by
  decide

/-- An element of order three does not have two-power order. -/
theorem h1_not_two_pow (g : Equiv.Perm (Fin 4)) (h3 : g ^ 3 = 1 ∧ g ≠ 1)
    (h2 : ∃ k : ℕ, orderOf g = 2 ^ k) : False := by
  obtain ⟨k, hk⟩ := h2
  rw [orderOf_eq_prime h3.1 h3.2] at hk
  cases k with
  | zero => simp at hk
  | succ k => rw [pow_succ] at hk; omega

/-- The Klein four group `V ⊴ S₄` as a finset. -/
def h1_Vfin : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

theorem h1_Vfin_mul : ∀ x ∈ h1_Vfin, ∀ y ∈ h1_Vfin, x * y ∈ h1_Vfin := by decide

theorem h1_Vfin_inv : ∀ x ∈ h1_Vfin, x⁻¹ ∈ h1_Vfin := by decide

theorem h1_Vfin_comm : ∀ x ∈ h1_Vfin, ∀ y ∈ h1_Vfin, x * y = y * x := by decide

theorem h1_Vfin_conj : ∀ x ∈ h1_Vfin, ∀ g : Equiv.Perm (Fin 4), g * x * g⁻¹ ∈ h1_Vfin := by
  decide

/-- The Klein four group as a subgroup of `S₄`. -/
def h1_V : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := ↑h1_Vfin
  mul_mem' {x y} hx hy := h1_Vfin_mul x hx y hy
  one_mem' := by decide
  inv_mem' {x} hx := h1_Vfin_inv x hx

theorem h1_V_normal : h1_V.Normal := ⟨fun x hx g ↦ h1_Vfin_conj x hx g⟩

/-- A cyclic subgroup of the Klein four group is subnormal in `S₄`: it is normal in the abelian
group `V`, which is normal in `S₄`. -/
theorem h1_zpowers_subnormal (g : Equiv.Perm (Fin 4)) (hg : g ∈ h1_V) :
    (Subgroup.zpowers g).IsSubnormal := by
  have hle : Subgroup.zpowers g ≤ h1_V := (Subgroup.zpowers_le).mpr hg
  refine Subgroup.IsSubnormal.step _ h1_V hle h1_V_normal.isSubnormal ?_
  rw [Subgroup.normal_subgroupOf_iff hle]
  intro x k hx hk
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hcomm : Commute k g := h1_Vfin_comm k hk g hg
  rw [(hcomm.zpow_right n).eq, mul_inv_cancel_right]
  exact hx

theorem sec6_6c_group_proof :
    (∀ K : Subgroup (Equiv.Perm (Fin 4)), (∃ g ∈ K, g.cycleType = {4}) →
        (∃ h ∈ K, h.cycleType = {3}) → K = ⊤) ∧
      (∀ g : Equiv.Perm (Fin 4), (∃ k : ℕ, orderOf g = 2 ^ k) → g ∈ alternatingGroup (Fin 4) →
        g ∈ ({1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
          Equiv.swap 0 3 * Equiv.swap 1 2} : Set (Equiv.Perm (Fin 4)))) ∧
      (∀ g : Equiv.Perm (Fin 4), (∃ k : ℕ, orderOf g = 2 ^ k) →
        g ^ 2 ∈ ({1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
          Equiv.swap 0 3 * Equiv.swap 1 2} : Set (Equiv.Perm (Fin 4)))) ∧
      (∀ g : Equiv.Perm (Fin 4), (∃ k : ℕ, orderOf g = 2 ^ k) → g ∈ alternatingGroup (Fin 4) →
        (Subgroup.zpowers g).IsSubnormal) := by
  have hV : ∀ g : Equiv.Perm (Fin 4), (∃ k : ℕ, orderOf g = 2 ^ k) →
      g ∈ alternatingGroup (Fin 4) →
      (g = 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ g = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
          g = Equiv.swap 0 3 * Equiv.swap 1 2) := by
    intro g h2 hA
    rcases h1_alt_cases g with hV | hs | h3
    · exact hV
    · exact absurd (mem_alternatingGroup.mp hA) hs
    · exact (h1_not_two_pow g h3 h2).elim
  refine ⟨h1_four_three, ?_, ?_, ?_⟩
  · intro g h2 hA
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hV g h2 hA
  · intro g h2
    rcases h1_sq_cases g with hV | h3
    · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hV
    · exact (h1_not_two_pow g h3 h2).elim
  · intro g h2 hA
    apply h1_zpowers_subnormal
    change g ∈ (h1_Vfin : Set (Equiv.Perm (Fin 4)))
    rw [Finset.mem_coe]
    unfold h1_Vfin
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hV g h2 hA

/-! ### The wreath example -/

theorem sec6_6c_wreath_proof :
    (blockPerm (Equiv.swap 0 1) 1 * blockSwap) ^ 2 = blockPerm (Equiv.swap 0 1) (Equiv.swap 0 1) ∧
      orderOf (blockPerm (Equiv.swap 0 1) 1 * blockSwap) = 4 ∧
      orderOf (blockPerm (finRotate 4) 1 * blockSwap) = 8 ∧
      (finRotate 4).cycleType = {4} ∧
      (blockPerm (finRotate 4) 1 * blockSwap) * (blockPerm (Equiv.swap 0 1) 1 * blockSwap)⁻¹ =
        blockPerm (finRotate 4 * Equiv.swap 0 1) 1 ∧
      finRotate 4 * Equiv.swap 0 1 ∈ alternatingGroup (Fin 4) := by
  refine ⟨by decide, ?_, ?_, cycleType_finRotate (n := 2), by decide, ?_⟩
  · exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  · exact orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
  · rw [mem_alternatingGroup]; decide

end SFSK
