-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Defs
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Group

/-! Subnormal closure, the twice-odd obstruction and the stability of the parts. -/

@[expose] public section
namespace SFSK
open Subgroup

variable {G : Type*} [Group G]

/-- Maximality among the subnormal subgroups inside the point stabilizer
makes the largest such subgroup invariant under that stabilizer. -/
private theorem largest_normal {B H : Subgroup G} (hBH : B ≤ H) (hBsn : B.IsSubnormal)
    (hBmax : ∀ K : Subgroup G, K ≤ H → K.IsSubnormal → K ≤ B) :
    (B.subgroupOf H).Normal := by
  constructor
  intro n hn g
  let f : G →* G := (MulAut.conj (g : G)).toMonoidHom
  have hsn : (B.map f).IsSubnormal :=
    hBsn.map (MulAut.conj (g : G)).surjective
  have hle : B.map f ≤ H := by
    rintro _ ⟨x, hx, rfl⟩
    exact H.mul_mem (H.mul_mem g.property (hBH hx)) (H.inv_mem g.property)
  exact hBmax _ hle hsn (Subgroup.mem_map.mpr ⟨n, hn, rfl⟩)

/-- Containment of all two-elements puts a Sylow two-subgroup in the intersection. -/
private theorem odd_relative_index [Finite G] (B U : Subgroup G)
    (h : ∀ u ∈ U, (∃ k : ℕ, orderOf u = 2 ^ k) → u ∈ B) : ¬ 2 ∣ B.relIndex U := by
  let P : Sylow 2 U := Classical.arbitrary _
  have hle : (P : Subgroup U) ≤ B.subgroupOf U := by
    intro u hu
    have ht := P.isPGroup'.exists_orderOf_eq_pow ⟨u, hu⟩
    rw [Subgroup.orderOf_mk] at ht
    obtain ⟨u, huU⟩ := u
    exact h u huU (by simpa only [Subgroup.orderOf_mk] using ht)
  exact fun hdiv => P.not_dvd_index (dvd_trans hdiv (Subgroup.index_dvd_of_le hle))

theorem sec6_8c_twice_odd_proof {G : Type*} [Group G] [Finite G] (N H B : Subgroup G) (hN : N.Normal)
    (hNidx : N.index = 2) (hH : H ≠ ⊤) (hBH : B ≤ H) (hBsn : B.IsSubnormal)
    (hBmax : ∀ K : Subgroup G, K ≤ H → K.IsSubnormal → K ≤ B)
    (hspan : ∀ u ∈ H ⊓ N, (∃ k : ℕ, orderOf u = 2 ^ k) →
      ∃ A : Subgroup G, u ∈ A ∧ A ≤ N ∧ A ≤ H ∧ (A.subgroupOf N).IsSubnormal)
    (c : G) (hcH : c ∈ H) (hc : c ^ 2 = 1) (hcgen : ∀ K : Subgroup G, K.IsSubnormal → c ∈ K → K = ⊤) :
    (B.subgroupOf H).Normal ∧ B.relIndex H % 4 = 2 := by
  have hnorm := largest_normal hBH hBsn hBmax
  refine ⟨hnorm, ?_⟩
  have hodd : ¬ 2 ∣ B.relIndex (N ⊓ H) := by
    apply odd_relative_index
    intro u hu hu2
    obtain ⟨A, huA, hAN, hAH, hsn⟩ := hspan u ⟨hu.2, hu.1⟩ hu2
    exact hBmax A hAH (IsSubnormal.trans hAN hsn hN.isSubnormal) huA
  have hupper : B.relIndex H ∣ 2 * B.relIndex (N ⊓ H) := by
    have hdiv := Subgroup.relIndex_dvd_of_le_left H (show B ⊓ N ≤ B from inf_le_left)
    rw [← Subgroup.relIndex_inf_mul_relIndex] at hdiv
    rw [mul_comm]
    exact dvd_trans hdiv (mul_dvd_mul_left _ (hNidx ▸ N.relIndex_dvd_index_of_normal H))
  have hcB : c ∉ B := fun h => hH (top_unique ((hcgen B hBsn h) ▸ hBH))
  let x : H := ⟨c, hcH⟩
  let f := QuotientGroup.mk' (B.subgroupOf H)
  have hx : x ^ 2 = 1 := Subtype.ext hc
  have hne : f x ≠ 1 := fun he => hcB ((QuotientGroup.eq_one_iff x).mp he)
  have hord : orderOf (f x) = 2 := orderOf_eq_prime (by rw [← map_pow, hx, map_one]) hne
  have heven : 2 ∣ B.relIndex H := hord ▸ orderOf_dvd_natCard (f x)
  obtain ⟨m, hm⟩ := heven
  rw [hm] at hupper ⊢
  have hm' : ¬ 2 ∣ m :=
    fun h => hodd (dvd_trans h (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hupper))
  omega

private theorem gen_in_closure (Q : Subgroup G) (a : G) : a ∈ subnormalClosure Q a :=
  Subgroup.mem_sInf.mpr (fun _ h => h.2.1)

private theorem closure_min {Q K : Subgroup G} {a : G} (hK : K ≤ Q) (ha : a ∈ K)
    (hs : (K.subgroupOf Q).IsSubnormal) : subnormalClosure Q a ≤ K :=
  sInf_le (show K ∈ {P : Subgroup G | P ≤ Q ∧ a ∈ P ∧ (P.subgroupOf Q).IsSubnormal}
    from ⟨hK, ha, hs⟩)

private theorem closure_inside {Q : Subgroup G} {a : G} (ha : a ∈ Q) :
    subnormalClosure Q a ≤ Q :=
  closure_min le_rfl ha (by rw [subgroupOf_self]; exact IsSubnormal.top)

private theorem closure_subnormal [Finite G] (Q : Subgroup G) (a : G) :
    ((subnormalClosure Q a).subgroupOf Q).IsSubnormal := by
  suffices ∀ s : Set (Subgroup G), (∀ P ∈ s, (P.subgroupOf Q).IsSubnormal) →
      ((sInf s).subgroupOf Q).IsSubnormal from this _ (fun _ h => h.2.2)
  intro s
  let _ : Finite (Subgroup G) :=
    Finite.of_injective (fun P : Subgroup G => (P : Set G)) SetLike.coe_injective
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty =>
    intro _
    rw [sInf_empty, top_subgroupOf]
    exact IsSubnormal.top
  | @insert P s _ _ ih =>
    intro h
    rw [sInf_insert]
    exact (h P (Set.mem_insert _ _)).inf (ih fun K hK => h K (Set.mem_insert_of_mem _ hK))

/-- Inside the least subnormal subgroup, the generator is in no proper normal subgroup. -/
private theorem generator_forces_top [Finite G] {Q : Subgroup G} {a : G}
    (ha : a ∈ Q) (A : Subgroup G) (he : A = subnormalClosure Q a)
    (u : A) (hu : (u : G) = a) (M : Subgroup A) [hM : M.Normal] (hum : u ∈ M) : M = ⊤ := by
  have hAQ : A ≤ Q := he.symm ▸ closure_inside ha
  have hsn : (A.subgroupOf Q).IsSubnormal := he.symm ▸ closure_subnormal Q a
  let B := M.map A.subtype
  have hBA : B ≤ A := map_subtype_le _
  have hBQ : (B.subgroupOf Q).IsSubnormal := by
    refine IsSubnormal.step _ (A.subgroupOf Q) (fun _ h => hBA h) hsn ?_
    constructor
    intro b hb g
    have hg : (g.val : G) ∈ A := g.property
    obtain ⟨b', hb', heq⟩ := Subgroup.mem_map.mp (show (b.val : G) ∈ B from hb)
    refine Subgroup.mem_map.mpr ⟨_, hM.conj_mem b' hb' ⟨g.val, hg⟩, ?_⟩
    change (g.val : G) * (b' : G) * (g.val : G)⁻¹ = (g.val : G) * (b.val : G) * (g.val : G)⁻¹
    rw [show (b' : G) = (b.val : G) from heq]
  have hAB : A ≤ B := by
    rw [he]
    exact closure_min (hBA.trans hAQ) (Subgroup.mem_map.mpr ⟨u, hum, hu⟩) hBQ
  apply map_subtype_inj.mp
  rw [Subgroup.map_top, range_subtype]
  exact hBA.antisymm hAB

private theorem commutator_in_kernel (N : Subgroup G) [N.Normal] (a : G) :
    ⁅N ⊔ zpowers a, N ⊔ zpowers a⁆ ≤ N := by
  rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator,
    commutator_self_eq_bot_iff, Subgroup.map_sup, QuotientGroup.ker_mk', QuotientGroup.map_mk'_self,
    bot_sup_eq, MonoidHom.map_zpowers]
  infer_instance

private theorem solvable_of_derived_inside {A N : Subgroup G} [Group.IsSolvable N]
    (hle : ⁅A,A⁆ ≤ N) : Group.IsSolvable A := by
  apply Group.isSolvable_commutator_iff.mp
  let f := A.subtype.comp (commutator A).subtype
  have h : ∀ u, f u ∈ N := by
    intro u
    apply hle
    rw [← map_subtype_commutator]
    exact Subgroup.mem_map.mpr ⟨u.val, u.property, rfl⟩
  apply Group.isSolvable_of_isSolvable_injective (f := f.codRestrict N h)
  intro x y hxy
  exact Subtype.ext (Subtype.ext (congrArg (fun n : N => (n : G)) hxy))

/-- In a solvable group, normal generation survives a change in the derived subgroup.
Otherwise a nontrivial solvable quotient would be equal to its own derived group. -/
private theorem change_generator {A : Type*} [Group A] [Group.IsSolvable A]
    {u v : A} (hgen : ∀ M : Subgroup A, M.Normal → u ∈ M → M = ⊤)
    (hdelta : u⁻¹ * v ∈ commutator A) (K : Subgroup A) (hsn : K.IsSubnormal)
    (hv : v ∈ K) : K = ⊤ := by
  by_contra hK
  obtain ⟨M, hM, hKM, hprop⟩ := hsn.exists_normal_and_le_and_lt_top_of_ne hK
  have hn : Nontrivial (A ⧸ M) := QuotientGroup.nontrivial_iff.mpr hprop.ne
  let f := QuotientGroup.mk' M
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective M
  have hfv : f v = 1 := (QuotientGroup.eq_one_iff _).mpr (hKM hv)
  let D := commutator (A ⧸ M)
  have hfu : f u ∈ D := by
    have hd : f (u⁻¹ * v) ∈ D := by
      change _ ∈ commutator (A ⧸ M)
      rw [← map_commutator_of_surjective hf]
      exact Subgroup.mem_map.mpr ⟨_, hdelta, rfl⟩
    simpa only [map_mul, map_inv, hfv, mul_one, inv_mem_iff] using hd
  have htop : D.comap f = ⊤ := hgen _ (by unfold D; infer_instance) hfu
  apply (Group.IsSolvable.commutator_lt_top_of_nontrivial (A ⧸ M)).ne
  apply top_unique
  intro z _
  obtain ⟨w, rfl⟩ := hf z
  exact show w ∈ D.comap f from htop.symm ▸ Subgroup.mem_top _

private theorem same_closure [Finite G] {Q : Subgroup G} {a b : G} (ha : a ∈ Q)
    (A : Subgroup G) (he : A = subnormalClosure Q a) (hsol : Group.IsSolvable A)
    (hdelta : a⁻¹ * b ∈ ⁅A,A⁆) : subnormalClosure Q b = A := by
  have hAQ : A ≤ Q := he.symm ▸ closure_inside ha
  have haA : a ∈ A := he.symm ▸ gen_in_closure Q a
  have hbA : b ∈ A := by
    simpa using A.mul_mem haA (commutator_le_self A hdelta)
  have hu : ∀ M : Subgroup A, M.Normal → (⟨a, haA⟩ : A) ∈ M → M = ⊤ :=
    fun M hM => generator_forces_top ha A he ⟨a, haA⟩ rfl M
  have hd : (⟨a, haA⟩ : A)⁻¹ * ⟨b, hbA⟩ ∈ commutator A := by
    rw [← map_subtype_commutator] at hdelta
    obtain ⟨w, hw, h⟩ := Subgroup.mem_map.mp hdelta
    exact (show w = (⟨a, haA⟩ : A)⁻¹ * ⟨b, hbA⟩ from Subtype.ext h) ▸ hw
  refine le_antisymm (closure_min hAQ hbA (he.symm ▸ closure_subnormal Q a)) ?_
  apply subgroupOf_eq_top.mp
  apply change_generator hu hd _ _ (show (⟨b, hbA⟩ : A) ∈ (subnormalClosure Q b).subgroupOf A
    from gen_in_closure Q b)
  rw [← comap_inclusion_subgroupOf hAQ]
  exact (closure_subnormal Q b).comap _

private theorem conj_closure [Finite G] {Q : Subgroup G} {a x : G}
    (ha : a ∈ Q) (hx : x ∈ normalizer (Q : Set G)) (hxa : Commute x a)
    {g : G} (hg : g ∈ subnormalClosure Q a) : x * g * x⁻¹ ∈ subnormalClosure Q a := by
  let A := subnormalClosure Q a
  let f := (MulAut.conj x).toMonoidHom
  let fQ : Q →* Q := (f.comp Q.subtype).codRestrict Q
    (fun q => (mem_normalizer_iff.mp hx q).mp q.property)
  let B := Q ⊓ A.comap f
  have haB : a ∈ B := by
    refine ⟨ha, ?_⟩
    change x * a * x⁻¹ ∈ A
    rw [hxa.eq, mul_inv_cancel_right]
    exact gen_in_closure Q a
  have hs : (B.subgroupOf Q).IsSubnormal := by
    have he : B.subgroupOf Q = (A.subgroupOf Q).comap fQ := by
      ext q
      change (_ ∧ f (q : G) ∈ A) ↔ f (q : G) ∈ A
      exact and_iff_right q.property
    rw [he]
    exact (closure_subnormal Q a).comap _
  exact (closure_min (show B ≤ Q from inf_le_left) haB hs hg).2

private theorem normalize_derived [Finite G] (N : Subgroup G) [N.Normal] {x a : G}
    (hxa : Commute x a) :
    let A := subnormalClosure (N ⊔ zpowers a) a
    x ∈ normalizer (⁅A,A⁆ : Subgroup G) := by
  let Q := N ⊔ zpowers a
  let A := subnormalClosure Q a
  have ha : a ∈ Q := mem_sup_right (mem_zpowers a)
  have hx : x ∈ normalizer (Q : Set G) := by
    rw [mem_normalizer_iff_map_conj_eq]
    unfold Q
    rw [Subgroup.map_sup, Normal.map_conj_eq N x, MonoidHom.map_zpowers]
    have hf : (MulAut.conj x).toMonoidHom a = a := by
      change x * a * x⁻¹ = a
      rw [hxa.eq, mul_inv_cancel_right]
    exact congrArg (fun b => N ⊔ zpowers b) hf
  have hA : x ∈ normalizer (A : Set G) := by
    refine mem_normalizer_iff.mpr fun g => ⟨conj_closure ha hx hxa, fun hg => ?_⟩
    have h := conj_closure ha (inv_mem hx) hxa.inv_left hg
    simpa [mul_assoc] using h
  change x ∈ normalizer (⁅A,A⁆ : Subgroup G)
  rw [mem_normalizer_iff_map_conj_eq, Subgroup.map_commutator,
    mem_normalizer_iff_map_conj_eq.mp hA]

/-- Congruence in a normalized subgroup persists under positive powers. -/
private theorem powers_same_coset {D : Subgroup G} {x z : G}
    (hx : x ∈ normalizer (D : Set G)) (hz : x⁻¹ * z ∈ D) (n : ℕ) :
    (x ^ n)⁻¹ * z ^ n ∈ D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hn := (mem_normalizer_iff''.mp hx _).mp ih
    convert D.mul_mem hn hz using 1
    group

private theorem commutes_two_part {x y : G} (h : IsTwoPart x y) : Commute x y := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h.1
  exact (Commute.refl x).zpow_right _

private theorem extract_two_part {x y : G} (h : IsTwoPart x y) {n : ℕ}
    (ho : n ≡ 0 [MOD orderOf (x * y⁻¹)]) (ht : n ≡ 1 [MOD orderOf y]) :
    x ^ n = y := by
  have ho' : (x * y⁻¹) ^ n = 1 := pow_eq_one_iff_modEq.mpr ho
  have ht' : y ^ n = y ^ 1 := pow_eq_pow_iff_modEq.mpr ht
  rw [(commutes_two_part h).inv_right.mul_pow, inv_pow, ht', pow_one, mul_inv_eq_one] at ho'
  exact ho'

/-- The same exponent extracts the two-primary parts of both elements. -/
private theorem common_power {x y z t : G} (hy : IsTwoPart x y) (ht : IsTwoPart z t) :
    ∃ n : ℕ, x ^ n = y ∧ z ^ n = t := by
  have hcop : Nat.Coprime (orderOf (x * y⁻¹) * orderOf (z * t⁻¹)) (orderOf y * orderOf t) := by
    obtain ⟨i, hi⟩ := hy.2.1
    obtain ⟨j, hj⟩ := ht.2.1
    rw [hi, hj, ← pow_add]
    exact (hy.2.2.mul ht.2.2).coprime_two_right.pow_right _
  obtain ⟨n, ho, hp⟩ := Nat.chineseRemainder hcop 0 1
  exact ⟨n, extract_two_part hy (ho.of_dvd (dvd_mul_right _ _)) (hp.of_dvd (dvd_mul_right _ _)),
    extract_two_part ht (ho.of_dvd (dvd_mul_left _ _)) (hp.of_dvd (dvd_mul_left _ _))⟩

private theorem coset_mem_iff {H : Subgroup G} {a b : G} (h : a⁻¹ * b ∈ H) :
    b ∈ H ↔ a ∈ H := by
  constructor
  · intro hb
    simpa using H.mul_mem hb (H.inv_mem h)
  · intro ha
    simpa using H.mul_mem ha h

private theorem same_ambient {N : Subgroup G} {a b : G} (h : a⁻¹ * b ∈ N) :
    N ⊔ zpowers b = N ⊔ zpowers a := by
  apply le_antisymm
  · exact sup_le le_sup_left (zpowers_le.mpr
      ((coset_mem_iff (mem_sup_left h)).mpr (mem_sup_right (mem_zpowers _))))
  · exact sup_le le_sup_left (zpowers_le.mpr
      ((coset_mem_iff (mem_sup_left h)).mp (mem_sup_right (mem_zpowers _))))

-- We retain the paper's two component hypotheses, although the proof only
-- needs the component exponent to be constant on cosets of the kernel.
set_option linter.unusedVariables false in
theorem sec6_1a_parts_proof {G : Type*} [Group G] [Finite G] (G₀ N : Subgroup G) (hG₀ : G₀.Normal)
    (hG₀idx : G₀.index ≤ 2) (hN : N.Normal) (hNsol : Group.IsSolvable N) (hNG₀ : N ≤ G₀)
    (x y z t : G) (hy : IsTwoPart x y)
    (hz : x⁻¹ * z ∈ ⁅stableClosure G₀ N x y, stableClosure G₀ N x y⁆) (ht : IsTwoPart z t) :
    stableClosure G₀ N z t = stableClosure G₀ N x y := by
  let d := partExp G₀ x
  let a := y ^ d
  let Q := N ⊔ zpowers a
  let A := subnormalClosure Q a
  have ha : a ∈ Q := mem_sup_right (mem_zpowers a)
  have hAQ : A ≤ Q := closure_inside ha
  have hN' : ⁅A,A⁆ ≤ N :=
    (commutator_mono hAQ hAQ).trans (commutator_in_kernel N a)
  have hcomp : z ∈ G₀ ↔ x ∈ G₀ := coset_mem_iff (hNG₀ (hN' hz))
  have hd : partExp G₀ z = d := by
    unfold d partExp
    by_cases hm : z ∈ G₀
    · rw [ite_eq_left hm, ite_eq_left (hcomp.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (mt hcomp.mpr hm)]
  have hnorm : x ∈ normalizer (⁅A,A⁆ : Subgroup G) :=
    normalize_derived N ((commutes_two_part hy).pow_right d)
  obtain ⟨n, hn, hn'⟩ := common_power hy ht
  have hdelta : a⁻¹ * t ^ d ∈ ⁅A,A⁆ := by
    unfold a
    rw [← hn, ← hn', ← pow_mul, ← pow_mul]
    exact powers_same_coset hnorm hz _
  unfold stableClosure
  rw [hd, same_ambient (hN' hdelta)]
  exact same_closure ha A rfl (solvable_of_derived_inside hN') hdelta

end SFSK
