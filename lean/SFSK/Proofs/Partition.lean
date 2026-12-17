-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Proofs.Parts
import Mathlib.Data.Nat.Factorization.Basic

/-! The parts form a conjugation-equivariant partition. -/
@[expose] public section
namespace SFSK
open Subgroup

variable {G : Type*} [Group G] [Finite G]

private theorem two_part_exists (x : G) : ∃ y, IsTwoPart x y := by
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
  obtain ⟨n, ho, ht⟩ := Nat.chineseRemainder (hm.coprime_two_right.pow_right k) 0 1
  refine ⟨x ^ n, pow_mem (mem_zpowers x) _, ?_, ?_⟩
  · have hd : orderOf (x ^ n) ∣ 2 ^ k := by
      rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, h, mul_comm n]
      exact mul_dvd_mul_left _ (Nat.modEq_zero_iff_dvd.mp ho)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨j, hj⟩
  · have hd : orderOf (x * (x ^ n)⁻¹) ∣ m := by
      rw [orderOf_dvd_iff_pow_eq_one, ((Commute.refl x).pow_right n).inv_right.mul_pow,
        inv_pow, ← pow_mul, mul_inv_eq_one, pow_eq_pow_iff_modEq, h]
      simpa using (ht.mul_right' m).symm
    exact Nat.not_even_iff_odd.mp fun he => hm.not_two_dvd_nat (dvd_trans he.two_dvd hd)

omit [Finite G] in
private theorem conjugate_two_part (g : G) {x y : G} (h : IsTwoPart x y) :
    IsTwoPart (MulAut.conj g x) (MulAut.conj g y) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h.1
    exact mem_zpowers_iff.mpr ⟨k, by rw [← map_zpow, hk]⟩
  · rw [MulEquiv.orderOf_eq]
    exact h.2.1
  · rw [← map_inv, ← map_mul, MulEquiv.orderOf_eq]
    exact h.2.2

omit [Finite G] in
private theorem map_closure_le {G' : Type*} [Group G'] (f : G →* G')
    (Q : Subgroup G) (R : Subgroup G') (hf : ∀ x ∈ Q, f x ∈ R) {a : G} (ha : a ∈ Q) :
    (subnormalClosure Q a).map f ≤ subnormalClosure R (f a) := by
  let f' := (f.comp Q.subtype).codRestrict R (fun q => hf q q.property)
  apply Subgroup.map_le_iff_le_comap.mpr
  intro x hx
  apply Subgroup.mem_sInf.mpr
  intro P hP
  let T := Q ⊓ P.comap f
  have hsn : (T.subgroupOf Q).IsSubnormal := by
    have he : T.subgroupOf Q = (P.subgroupOf R).comap f' := by
      ext q
      exact and_iff_right q.property
    rw [he]
    exact hP.2.2.comap f'
  exact (Subgroup.mem_sInf.mp hx T ⟨inf_le_left, ⟨ha, hP.2.1⟩, hsn⟩).2

omit [Finite G] in
private theorem conjugate_closure (G₀ N : Subgroup G) [G₀.Normal] [N.Normal] (g x y : G) :
    (stableClosure G₀ N x y).map (MulAut.conj g) ≤
      stableClosure G₀ N (MulAut.conj g x) (MulAut.conj g y) := by
  have hiff : MulAut.conj g x ∈ G₀ ↔ x ∈ G₀ := by
    rw [MulAut.conj_apply]
    have hg : g ∈ normalizer (G₀ : Set G) := by
      rw [Subgroup.normalizer_eq_top]
      exact Subgroup.mem_top _
    exact (mem_normalizer_iff.mp hg x).symm
  have hd : partExp G₀ (MulAut.conj g x) = partExp G₀ x := by
    unfold partExp
    by_cases hx : x ∈ G₀
    · rw [ite_eq_left hx, ite_eq_left (hiff.mpr hx)]
    · rw [ite_eq_right hx, ite_eq_right (mt hiff.mp hx)]
  unfold stableClosure
  rw [hd, ← map_pow]
  apply map_closure_le _ _ _ _ (mem_sup_right (mem_zpowers _))
  have hm : (N ⊔ zpowers (y ^ partExp G₀ x)).map (MulAut.conj g) =
      N ⊔ zpowers (MulAut.conj g (y ^ partExp G₀ x)) := by
    rw [Subgroup.map_sup, Normal.map_conj_eq, MonoidHom.map_zpowers]
    rfl
  intro b hb
  exact hm ▸ (show (MulAut.conj g b) ∈ (N ⊔ zpowers (y ^ partExp G₀ x)).map (MulAut.conj g)
    from Subgroup.mem_map.mpr ⟨b, hb, rfl⟩)

theorem sec6_1a_partition_proof (G₀ N : Subgroup G) (hG₀ : G₀.Normal)
    (hidx : G₀.index ≤ 2) (hN : N.Normal) (hsol : Group.IsSolvable N) (hle : N ≤ G₀) :
    let rel := fun x z : G => ∃ y, IsTwoPart x y ∧
      x⁻¹ * z ∈ ⁅stableClosure G₀ N x y, stableClosure G₀ N x y⁆
    Equivalence rel ∧ ∀ g x z : G, rel x z → rel (g * x * g⁻¹) (g * z * g⁻¹) := by
  intro rel
  have he := sec6_1a_parts_proof G₀ N hG₀ hidx hN hsol hle
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := two_part_exists x
    exact ⟨y, hy, by simp⟩
  · rintro x z ⟨y, hy, hz⟩
    obtain ⟨t, ht⟩ := two_part_exists z
    refine ⟨t, ht, ?_⟩
    rw [he x y z t hy hz ht]
    simpa using inv_mem hz
  · rintro x z w ⟨y, hy, hz⟩ ⟨t, ht, hw⟩
    rw [he x y z t hy hz ht] at hw
    exact ⟨y, hy, by simpa [mul_assoc] using mul_mem hz hw⟩
  · rintro g x z ⟨y, hy, hz⟩
    refine ⟨_, conjugate_two_part g hy, ?_⟩
    have hm := conjugate_closure G₀ N g x y
    apply commutator_mono hm hm
    rw [← Subgroup.map_commutator]
    refine Subgroup.mem_map.mpr ⟨_, hz, ?_⟩
    rw [map_mul, map_inv]
    rfl

end SFSK
