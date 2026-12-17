-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Abstract group theory of §6.7–§6.8

* A group of order `2m`, `m` odd, has a normal subgroup of index two (the kernel of the sign of
  the regular representation) complementing any involution.
* In such a group all involutions are conjugate (Sylow two-subgroups have order two).
* The centralizer test (6.13) holds for groups of odd order, and when every two-element lies in
  a normal two-subgroup.
-/

@[expose] public section

namespace SFSK

/-! ## The sign kernel -/

/-- Left multiplication by an involution of a group of order `2m`, `m` odd, is an odd
permutation. -/
lemma h2_sign_toPerm_involution {H : Type*} [Group H] [Fintype H] [DecidableEq H] (m : ℕ)
    (hm : Odd m) (hcard : Nat.card H = 2 * m) (c : H) (hc : orderOf c = 2) :
    Equiv.Perm.sign (MulAction.toPerm c : Equiv.Perm H) = -1 := by
  have hc2 : (MulAction.toPerm c : Equiv.Perm H) ^ 2 = 1 := by
    rw [← MulAction.toPermHom_apply, ← map_pow, ← hc, pow_orderOf_eq_one, map_one]
  have hc1 : c ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hc
    exact absurd hc (by norm_num)
  have hfix : Fintype.card (Function.fixedPoints (MulAction.toPerm c : Equiv.Perm H)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ hc1 ?_⟩
    have hx' : c * x = x := hx
    simpa using hx'
  rw [Equiv.Perm.sign_of_pow_two_eq_one hc2, hfix, ← Nat.card_eq_fintype_card, hcard,
    Nat.sub_zero, Nat.mul_div_cancel_left _ (by norm_num), hm.neg_one_pow]

theorem sec6_7a_sign_kernel_proof {H : Type*} [Group H] [Finite H] (m : ℕ) (hm : Odd m)
    (hcard : Nat.card H = 2 * m) (c : H) (hc : orderOf c = 2) :
    ∃ J : Subgroup H, J.Normal ∧ J.index = 2 ∧ Nat.card J = m ∧ c ∉ J ∧
      J.IsComplement' (Subgroup.zpowers c) := by
  classical
  have := Fintype.ofFinite H
  let φ : H →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom H H)
  have hφc : φ c = -1 := h2_sign_toPerm_involution m hm hcard c hc
  have hsurj : Function.Surjective φ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨c, hφc⟩
  have hindex : φ.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  have hcardJ : Nat.card φ.ker = m := by
    have h := φ.ker.card_mul_index
    rw [hindex, hcard] at h
    omega
  refine ⟨φ.ker, inferInstance, hindex, hcardJ, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, hφc]
    decide
  · refine Subgroup.isComplement'_of_coprime ?_ ?_
    · rw [hcardJ, Nat.card_zpowers, hc, hcard, mul_comm]
    · rw [hcardJ, Nat.card_zpowers, hc]
      exact Nat.coprime_two_right.mpr hm

/-! ## Involutions in a group of order twice an odd number -/

/-- In a group of order `2m`, `m` odd, a Sylow two-subgroup containing an involution `c` is
`⟨c⟩`. -/
lemma h2_sylow_eq_zpowers {G : Type*} [Group G] [Finite G] (m : ℕ) (hm : Odd m)
    (hcard : Nat.card G = 2 * m) (c : G) (hc : orderOf c = 2) (P : Sylow 2 G)
    (hP : Subgroup.zpowers c ≤ P) : (P : Subgroup G) = Subgroup.zpowers c := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).mp P.isPGroup'
  have hdvd : Nat.card (P : Subgroup G) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
  have hle : Nat.card (Subgroup.zpowers c) ≤ Nat.card (P : Subgroup G) := Subgroup.card_le_of_le hP
  rw [Nat.card_zpowers, hc, hk] at hle
  rw [hk, hcard] at hdvd
  have hk1 : k = 1 := by
    rcases k with _ | _ | k
    · norm_num at hle
    · rfl
    · exfalso
      have h4 : 4 ∣ 2 * m := dvd_trans ⟨2 ^ k, by ring⟩ hdvd
      obtain ⟨r, hr⟩ := hm
      omega
  refine (Subgroup.eq_of_le_of_card_ge hP ?_).symm
  rw [hk, hk1, Nat.card_zpowers, hc, pow_one]

/-- The elements of `⟨c'⟩` for an involution `c'` are `1` and `c'`. -/
lemma h2_mem_zpowers_involution {G : Type*} [Group G] [Finite G] (c' x : G) (hc' : orderOf c' = 2)
    (hx : x ∈ Subgroup.zpowers c') : x = 1 ∨ x = c' := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf, hc', Finset.mem_image] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  rw [Finset.mem_range] at ha
  interval_cases a <;> simp

open scoped Pointwise in
theorem sec6_7c_involutions_conjugate_proof {G : Type*} [Group G] [Finite G] (m : ℕ) (hm : Odd m)
    (hcard : Nat.card G = 2 * m) (c c' : G) (hc : orderOf c = 2) (hc' : orderOf c' = 2) :
    IsConj c c' := by
  have hpc : IsPGroup 2 (Subgroup.zpowers c) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hc, pow_one])
  have hpc' : IsPGroup 2 (Subgroup.zpowers c') :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hc', pow_one])
  obtain ⟨P, hP⟩ := hpc.exists_le_sylow
  obtain ⟨P', hP'⟩ := hpc'.exists_le_sylow
  have e1 := h2_sylow_eq_zpowers m hm hcard c hc P hP
  have e2 := h2_sylow_eq_zpowers m hm hcard c' hc' P' hP'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P P'
  have h3 : MulAut.conj g • Subgroup.zpowers c = Subgroup.zpowers c' := by
    rw [← e1, ← e2, ← Sylow.coe_subgroup_smul, hg]
  have hmem : g * c * g⁻¹ ∈ Subgroup.zpowers c' := by
    rw [← h3]
    have := Subgroup.smul_mem_pointwise_smul c (MulAut.conj g) _ (Subgroup.mem_zpowers c)
    simpa [MulAut.smul_def, MulAut.conj_apply] using this
  have hc1 : c ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hc
    exact absurd hc (by norm_num)
  rw [isConj_iff]
  refine ⟨g, ?_⟩
  rcases h2_mem_zpowers_involution c' _ hc' hmem with h | h
  · exfalso
    apply hc1
    have : g * c = g := by simpa [mul_inv_eq_one] using h
    simpa using this
  · exact h

/-! ## The centralizer test -/

/-- In a finite group satisfying the normalizer condition every subgroup is subnormal. -/
lemma h2_isSubnormal_of_normalizerCondition {P : Type*} [Group P] [Finite P]
    (hnc : NormalizerCondition P) (K : Subgroup P) : K.IsSubnormal := by
  have : Finite (Subgroup P) := Finite.of_injective _ SetLike.coe_injective
  refine WellFoundedGT.induction K ?_
  intro K ih
  rcases eq_or_ne K ⊤ with rfl | hK
  · exact Subgroup.IsSubnormal.top
  · have hlt : K < Subgroup.normalizer (K : Set P) := hnc K hK.lt_top
    exact Subgroup.IsSubnormal.step K _ hlt.le (ih _ hlt) Subgroup.normal_in_normalizer

/-- A cyclic subgroup of a normal finite two-subgroup is subnormal. -/
lemma h2_zpowers_isSubnormal {G : Type*} [Group G] [Finite G] (P : Subgroup G) (hP : P.Normal)
    (hP2 : IsPGroup 2 P) (y : G) (hyP : y ∈ P) : (Subgroup.zpowers y).IsSubnormal := by
  have := hP2.isNilpotent
  have hnc := Group.normalizerCondition_of_isNilpotent (G := P)
  have hle : Subgroup.zpowers y ≤ P := (Subgroup.zpowers_le).mpr hyP
  exact Subgroup.IsSubnormal.trans hle (h2_isSubnormal_of_normalizerCondition hnc _)
    hP.isSubnormal

/-- If every two-element generates a subnormal subgroup, the centralizer test (6.13) holds:
`A_y ≤ ⟨y⟩` is abelian, so its derived group is trivial. -/
lemma h2_centralizerTest_of_subnormal {G : Type*} [Group G] (N : Subgroup G)
    (h : ∀ y : G, (∃ k : ℕ, orderOf y = 2 ^ k) → (Subgroup.zpowers y).IsSubnormal) :
    CentralizerTest N := by
  intro y hy g hg _
  have hA : subnormalClosure (N ⊔ Subgroup.zpowers y) y ≤ Subgroup.zpowers y := by
    unfold subnormalClosure
    exact sInf_le ⟨le_sup_right, Subgroup.mem_zpowers y, (h y hy).subgroupOf⟩
  have hcomm : ⁅Subgroup.zpowers y, Subgroup.zpowers y⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (Subgroup.le_centralizer _)
  have hg' := Subgroup.commutator_mono hA hA hg
  rw [hcomm] at hg'
  exact (Subgroup.mem_bot).mp hg'

theorem sec6_8b_odd_order_proof {G : Type*} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    (N : Subgroup G) : CentralizerTest N := by
  refine h2_centralizerTest_of_subnormal N ?_
  rintro y ⟨k, hk⟩
  have hdvd : orderOf y ∣ Nat.card G := orderOf_dvd_natCard y
  have hy1 : orderOf y = 1 := by
    rcases k with _ | k
    · simpa using hk
    · exfalso
      have htwo : 2 ∣ Nat.card G := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) (hk ▸ hdvd)
      exact hodd.not_two_dvd_nat htwo
  rw [orderOf_eq_one_iff.mp hy1, Subgroup.zpowers_one_eq_bot]
  exact Subgroup.IsSubnormal.bot

theorem sec6_8b_normal_two_subgroup_proof {G : Type*} [Group G] [Finite G] (P N : Subgroup G)
    (hP : P.Normal) (hP2 : IsPGroup 2 P) (hy : ∀ y : G, (∃ k : ℕ, orderOf y = 2 ^ k) → y ∈ P) :
    (∀ y : G, (∃ k : ℕ, orderOf y = 2 ^ k) → (Subgroup.zpowers y).IsSubnormal) ∧
      CentralizerTest N := by
  have hsub : ∀ y : G, (∃ k : ℕ, orderOf y = 2 ^ k) → (Subgroup.zpowers y).IsSubnormal :=
    fun y hy2 ↦ h2_zpowers_isSubnormal P hP hP2 y (hy y hy2)
  exact ⟨hsub, h2_centralizerTest_of_subnormal N hsub⟩

end SFSK
