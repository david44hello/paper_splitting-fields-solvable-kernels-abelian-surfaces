-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Defs
import SFSK.Proofs.GroupsAbstract
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Groups of twice odd order

We give an alternative construction for the finite group assertion of §6.7,
assuming solvability of the group to be embedded.

First a coprime regular wreath product ensures that the image contains no
nontrivial subnormal subgroup. This property passes to larger overgroups.
In a second wreath product, repeat the two coordinates from the sign-kernel
embedding around the rotation orbits of a dihedral group. Each orbit length
is the size of the sign kernel. This puts the image in the normal closure of
a reflection. In that closure all involutions are conjugate, so the image
of the chosen involution normally generates the whole closure.
-/

@[expose] public section

namespace SFSK
namespace Realization
open Subgroup RegularWreathProduct
open scoped commutatorElement

variable {D H W : Type} [Group D] [Group H] [Group W]

private def base : (H → D) →* D ≀ᵣ H where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f g := by ext <;> simp

private theorem wreath_solvable [Group.IsSolvable H] [Group.IsSolvable D] :
    Group.IsSolvable (D ≀ᵣ H) := by
  have hfun : Group.IsSolvable (H → D) := by
    obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := D)
    refine ⟨⟨n, le_bot_iff.mp ?_⟩⟩
    intro f hf
    apply Subgroup.mem_bot.mpr
    funext i
    have hle := map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom (fun _ : H => D) i) n
    rw [hn] at hle
    exact Subgroup.mem_bot.mp (hle (Subgroup.mem_map.mpr ⟨_, hf, rfl⟩))
  refine Group.isSolvable_of_ker_le_range (base : (H → D) →* D ≀ᵣ H)
    (rightHom : D ≀ᵣ H →* H) ?_
  intro w hw
  exact ⟨w.left, RegularWreathProduct.ext rfl (show w.right = 1 from hw).symm⟩

private theorem section_injective : Function.Injective (inl : H →* D ≀ᵣ H) :=
  fun _ _ h => congrArg RegularWreathProduct.right h

/-- Centralization propagates up a subnormal chain when the two exponents are coprime. -/
private theorem propagate {K B : Subgroup W} [B.Normal] (hK : K.IsSubnormal)
    (n m : ℕ) (hcop : n.Coprime m) (hB : ∀ b ∈ B, b ^ m = 1)
    (htriv : ∀ b ∈ B, b ∈ K → b = 1) {y : W} (hy : y ∈ K) (hpow : y ^ n = 1) :
    ∀ v ∈ B, Commute y v := by
  obtain ⟨k, F, hmono, hnorm, hzero, htop⟩ := hK.exists_chain
  have h (i : ℕ) : ∀ v ∈ B, v ∈ F i → Commute y v := by
    induction i with
    | zero =>
      rw [hzero]
      intro v hv hv'
      rw [htriv _ hv hv']
      exact Commute.one_right _
    | succ i ih =>
      intro v hv hv'
      have hy' : y ∈ F i := hmono (Nat.zero_le _) (hzero.symm ▸ hy)
      have hvn := (normal_subgroupOf_iff_le_normalizer (hmono (Nat.le_succ i))).mp (hnorm i) hv'
      have hd : ⁅y,v⁆ ∈ F i := by
        have hvy := (mem_normalizer_iff.mp hvn _).mp ((F i).inv_mem hy')
        rw [commutatorElement_def, mul_assoc, mul_assoc]
        exact (F i).mul_mem hy' (by simpa [mul_assoc] using hvy)
      have hdB : ⁅y,v⁆ ∈ B :=
        commutator_le_right (F i) B (commutator_mem_commutator hy' hv)
      have hdn : ⁅y,v⁆ ^ n = 1 := by
        rw [(ih _ hdB hd).commutatorElement_pow_left, hpow, commutatorElement_one_left]
      exact commutatorElement_eq_one_iff_commute.mp (orderOf_eq_one_iff.mp
        (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hdn)
          (orderOf_dvd_of_pow_eq_one (hB _ hdB))))
  exact fun v hv => h k v hv (htop.symm ▸ Subgroup.mem_top _)

private theorem thin_section [Finite H] [Finite D] [Nontrivial D]
    (hcop : (Nat.card H).Coprime (Nat.card D)) (K : Subgroup (D ≀ᵣ H))
    (hle : K ≤ (inl : H →* D ≀ᵣ H).range) (hsn : K.IsSubnormal) : K = ⊥ := by
  classical
  let B := (rightHom : D ≀ᵣ H →* H).ker
  have hB : ∀ v ∈ B, v ^ Nat.card D = 1 := by
    intro v hv
    have he : v = base v.left := RegularWreathProduct.ext rfl hv
    rw [he, ← map_pow, show v.left ^ Nat.card D = 1 from funext fun i => pow_card_eq_one',
      map_one]
  have htriv : ∀ v ∈ B, v ∈ K → v = 1 := by
    intro v hv hv'
    obtain ⟨h, rfl⟩ := hle hv'
    rw [show h = 1 from hv, map_one]
  refine (Subgroup.eq_bot_iff_forall _).mpr ?_
  intro w hw
  obtain ⟨y, rfl⟩ := hle hw
  have hpow : (inl y : D ≀ᵣ H) ^ Nat.card H = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  have hcomm := propagate hsn _ _ hcop hB htriv hw hpow
  obtain ⟨a, ha⟩ := exists_ne (1 : D)
  let f : H → D := fun i => if i = 1 then a else 1
  have he := congrArg (fun u : D ≀ᵣ H => u.left y) (hcomm (base f) (show base f ∈ B from rfl)).eq
  by_cases hy : y = 1
  · rw [hy, map_one]
  · exfalso
    apply ha
    change (1 : D) * f (y⁻¹ * y) = f y * 1 at he
    simpa [f, hy] using he

/-- A cyclic group of size one more than the original group supplies a
nontrivial coprime base. The regular action detects every nonidentity element. -/
private theorem first_embedding [Finite H] [Group.IsSolvable H]
    (m : ℕ) (hm : Odd m) (hcard : Nat.card H = 2 * m) :
    ∃ (T : Type) (_ : Group T) (_ : Finite T) (j : H →* T), Function.Injective j ∧
      Group.IsSolvable T ∧ (∃ k : ℕ, Odd k ∧ Nat.card T = 2 * k) ∧
      (∀ K : Subgroup T, K ≤ j.range → K.IsSubnormal → K = ⊥) := by
  let D := Multiplicative (ZMod (Nat.card H + 1))
  have hsize : Nat.card D = Nat.card H + 1 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  have hodd : Odd (Nat.card D) := by
    rw [hsize, hcard]
    exact ⟨m, rfl⟩
  have hnt : Nontrivial D := by
    apply (Finite.one_lt_card_iff_nontrivial).mp
    rw [hsize]
    have hp := Nat.card_pos (α := H)
    omega
  have hcop : (Nat.card H).Coprime (Nat.card D) := by
    rw [hsize, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  refine ⟨D ≀ᵣ H, inferInstance, inferInstance, inl, section_injective, wreath_solvable,
    ⟨Nat.card D ^ Nat.card H * m, hodd.pow.mul hm, ?_⟩, thin_section hcop⟩
  rw [RegularWreathProduct.card, hcard]
  ring

open DihedralGroup
variable {m : ℕ}

private def parity (m : ℕ) : DihedralGroup m →* ℤˣ where
  toFun
    | r _ => 1
    | sr _ => -1
  map_one' := rfl
  map_mul' g h := by cases g <;> cases h <;> simp

private theorem dihedral_solvable (m : ℕ) : Group.IsSolvable (DihedralGroup m) := by
  let rotations : Multiplicative (ZMod m) →* DihedralGroup m :=
    { toFun := fun u => r u.toAdd
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine Group.isSolvable_of_ker_le_range rotations (parity m) ?_
  rintro (i | i) h
  · exact ⟨Multiplicative.ofAdd i, rfl⟩
  · exact absurd (show (-1 : ℤˣ) = 1 from h) (by decide)

private def reflection (m : ℕ) : ℤˣ →* DihedralGroup m where
  toFun u := if u = 1 then 1 else sr 0
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [show (-1 : ℤˣ) ≠ 1 by decide]

private theorem parity_reflection (u : ℤˣ) : parity m (reflection m u) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one, map_one]
  · change parity m (if (-1 : ℤˣ) = 1 then 1 else sr 0) = -1
    rw [ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1)]
    rfl

private def liftSign (c : H) (u : ℤˣ) : H := if u = 1 then 1 else c

private theorem sign_lift (σ : H →* ℤˣ) {c : H} (hc : σ c = -1) (u : ℤˣ) :
    σ (liftSign c u) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [liftSign, hc, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The two cosets give the coordinates of a regular wreath embedding.
We repeat each coordinate on the corresponding half of the dihedral group. -/
private def liftCoord (σ : H →* ℤˣ) {c : H} (hc : σ c = -1)
    (h : H) (u : ℤˣ) : σ.ker :=
  ⟨(liftSign c u)⁻¹ * h * liftSign c ((σ h)⁻¹ * u), by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, sign_lift σ hc, sign_lift σ hc]
    group⟩

private def repeatEmbedding (m : ℕ) (σ : H →* ℤˣ) {c : H} (hc : σ c = -1) :
    H →* (σ.ker ≀ᵣ DihedralGroup m) where
  toFun h := ⟨fun i => liftCoord σ hc h (parity m i), reflection m (σ h)⟩
  map_one' := by
    apply RegularWreathProduct.ext
    · funext i
      apply Subtype.ext
      simp [liftCoord]
    · simp
  map_mul' h k := by
    apply RegularWreathProduct.ext
    · funext i
      apply Subtype.ext
      simp only [mul_left, Pi.mul_apply, Subgroup.coe_mul, liftCoord, map_mul, map_inv, parity_reflection,
        mul_inv_rev, mul_assoc]
      group
    · simp

private theorem repeat_injective (m : ℕ) (σ : H →* ℤˣ) {c : H} (hc : σ c = -1) :
    Function.Injective (repeatEmbedding m σ hc) := by
  intro h k he
  have hs : σ h = σ k := by
    have := congrArg (fun w => parity m (RegularWreathProduct.right w)) he
    change parity m (reflection m (σ h)) = parity m (reflection m (σ k)) at this
    simpa only [parity_reflection] using this
  have := congrArg (fun w : σ.ker ≀ᵣ DihedralGroup m => (w.left 1 : H)) he
  simpa [repeatEmbedding, liftCoord, hs] using this

/-- Killing a reflection kills every rotation of odd order. -/
private theorem kills_dihedral (hm : Odd m) (f : DihedralGroup m →* W)
    (hs : f (sr 0) = 1) : ∀ i, f i = 1 := by
  have hrot (i : ZMod m) : f (r i) = 1 := by
    have h2 : f (r i) ^ 2 = 1 := by
      have h : r i * sr 0 * r i = sr 0 := by simp
      simpa only [map_mul, hs, mul_one, sq] using congrArg f h
    have hodd : f (r i) ^ m = 1 := by
      rw [← map_pow, r_pow, ZMod.natCast_self, mul_zero, r_zero, map_one]
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hm.coprime_two_left
      (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hodd))
  rintro (i | i)
  · exact hrot i
  · rw [show sr i = sr 0 * r i by simp, map_mul, hs, hrot, mul_one]

private theorem power_step [NeZero m] (x : D) (hx : x ^ m = 1) (i : ZMod m) :
    x ^ (i - 1).val * x = x ^ i.val := by
  rw [← pow_succ, pow_eq_pow_iff_modEq]
  apply Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hx)
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
  simp

/-- On the two rotation orbits put successive powers of the two values,
running in opposite directions. Translating once and dividing cancels
all the powers except a copy of the desired value in every coordinate. -/
private theorem repeated_base [NeZero m] (hD : Nat.card D = m)
    (f : D ≀ᵣ DihedralGroup m →* W)
    (hrot : f (inl (r 1)) = 1) (u : ℤˣ → D) :
    f (base (fun i => u (parity m i))) = 1 := by
  let v : DihedralGroup m → D
    | r i => u 1 ^ i.val
    | sr i => u (-1) ^ (-i).val
  let w : DihedralGroup m → D := fun i => u (parity m i)
  have hv (i : DihedralGroup m) : v ((r 1)⁻¹ * i) * w i = v i := by
    have hp (x : D) : x ^ m = 1 := hD ▸ pow_card_eq_one'
    cases i with
    | r i =>
      rw [inv_r, r_mul_r, add_comm, ← sub_eq_add_neg]
      exact power_step _ (hp _) i
    | sr i =>
      rw [inv_r, r_mul_sr]
      change u (-1) ^ (-(i - -1)).val * u (-1) = u (-1) ^ (-i).val
      rw [show -(i - -1) = -i - 1 by abel]
      exact power_step _ (hp _) (-i)
  have he : (inl (r 1) : D ≀ᵣ DihedralGroup m) * base v * (inl (r 1))⁻¹ * base w =
      base v := by
    apply RegularWreathProduct.ext
    · funext i
      simpa [base] using hv i
    · simp [base]
  have := congrArg f he
  simpa only [map_mul, map_inv, hrot, one_mul, inv_one, mul_one, mul_eq_left] using this

/-- The repeated embedding lands in the normal closure of a single reflection. -/
private theorem repeat_mem [NeZero m] (hm : Odd m) (σ : H →* ℤˣ)
    (hsize : Nat.card σ.ker = m) {c : H} (hc : σ c = -1) (h : H) :
    repeatEmbedding m σ hc h ∈ normalClosure {(inl (sr 0) : σ.ker ≀ᵣ DihedralGroup m)} := by
  let s : σ.ker ≀ᵣ DihedralGroup m := inl (sr 0)
  let N := normalClosure {s}
  let f := QuotientGroup.mk' N
  have hs : f s = 1 := (QuotientGroup.eq_one_iff _).mpr
    (subset_normalClosure (Set.mem_singleton _))
  have hz : ∀ i : DihedralGroup m, f (inl i) = 1 := kills_dihedral hm (f.comp inl) hs
  have hb := repeated_base hsize f (hz (r 1)) (liftCoord σ hc h)
  have he : repeatEmbedding m σ hc h = base (fun i => liftCoord σ hc h (parity m i)) *
      inl (reflection m (σ h)) := by
    apply RegularWreathProduct.ext
    · funext i
      simp [repeatEmbedding, base]
    · simp [repeatEmbedding, base]
  apply (QuotientGroup.eq_one_iff (N := N) _).mp
  change f _ = 1
  rw [he, map_mul, hb, hz, one_mul]

/-- A subgroup of a group of twice odd order that contains an involution
itself has twice odd order. -/
private theorem closure_size [Finite W] (k : ℕ) (hk : Odd k) (hw : Nat.card W = 2 * k)
    {s : W} (hs : orderOf s = 2) :
    ∃ j : ℕ, Odd j ∧ Nat.card (normalClosure {s}) = 2 * j := by
  let N := normalClosure {s}
  have hsN : s ∈ N := subset_normalClosure (Set.mem_singleton _)
  have he : 2 ∣ Nat.card N := hs ▸ N.orderOf_dvd_natCard hsN
  obtain ⟨j, hj⟩ := he
  have hd := N.card_subgroup_dvd_card
  rw [hj, hw] at hd
  exact ⟨j, Nat.coprime_two_left.mp (hk.coprime_two_left.of_dvd_right
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)), hj⟩

/-- All involutions in the normal closure are conjugate inside it. Hence any
one of them is in no proper subnormal subgroup of the closure. -/
private theorem closure_generator [Finite W] {s : W} (hs : orderOf s = 2)
    (j : ℕ) (hj : Odd j) (hcard : Nat.card (normalClosure {s}) = 2 * j)
    (v : normalClosure {s}) (hv : orderOf v = 2)
    (K : Subgroup (normalClosure {s})) (hK : K.IsSubnormal) (hmem : v ∈ K) :
    K = ⊤ := by
  by_contra hk
  obtain ⟨M, hn, hle, hlt⟩ := hK.exists_normal_and_le_and_lt_top_of_ne hk
  let N := normalClosure {s}
  have hsub : N ≤ M.map N.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    have hxN : x ∈ N := conjugatesOfSet_subset_normalClosure hx
    obtain ⟨a, ha, hac⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain rfl : a = s := ha
    obtain ⟨w, hw⟩ := isConj_iff.mp hac
    have hx2 : orderOf (⟨x, hxN⟩ : N) = 2 := by
      rw [Subgroup.orderOf_mk, ← hw]
      exact ((MulAut.conj w).orderOf_eq _).trans hs
    obtain ⟨b, hb⟩ := isConj_iff.mp (sec6_7c_involutions_conjugate_proof j hj hcard v
      (⟨x, hxN⟩ : N) hv hx2)
    exact Subgroup.mem_map.mpr ⟨⟨x, hxN⟩, hb ▸ hn.conj_mem _ (hle hmem) b, rfl⟩
  apply hlt.ne
  apply map_subtype_inj.mp
  rw [Subgroup.map_top, range_subtype]
  exact (map_subtype_le _).antisymm hsub

/-- Repeating the two coordinates of the usual sign-kernel wreath embedding
yields an overgroup normally generated by the specified involution. -/
private theorem second_embedding [Finite H] [Group.IsSolvable H]
    (m : ℕ) (hm : Odd m) (hcard : Nat.card H = 2 * m) (c : H) (hc : orderOf c = 2) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (j : H →* G), Function.Injective j ∧
      Group.IsSolvable G ∧ (∃ k : ℕ, Odd k ∧ Nat.card G = 2 * k) ∧
      (∀ K : Subgroup G, K.IsSubnormal → j c ∈ K → K = ⊤) := by
  classical
  let _ := Fintype.ofFinite H
  let _ : NeZero m := ⟨by rintro rfl; exact hm.not_two_dvd_nat (dvd_zero _)⟩
  let σ : H →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom H H)
  have hσ : σ c = -1 := h2_sign_toPerm_involution m hm hcard c hc
  have hsurj : Function.Surjective σ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one σ⟩
    · exact ⟨c, hσ⟩
  have hsize : Nat.card σ.ker = m := by
    have hi : σ.ker.index = 2 := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
        Nat.card_eq_fintype_card, Fintype.card_units_int]
    have he := σ.ker.card_mul_index
    rw [hi, hcard] at he
    omega
  let W := σ.ker ≀ᵣ DihedralGroup m
  have hd : Group.IsSolvable (DihedralGroup m) := dihedral_solvable m
  have hsol : Group.IsSolvable W := wreath_solvable
  let s : W := inl (sr 0)
  have hs : orderOf s = 2 := by
    unfold s
    rw [orderOf_injective _ section_injective, orderOf_sr]
  have hW : Nat.card W = 2 * (m ^ (2*m) * m) := by
    unfold W
    rw [RegularWreathProduct.card, hsize, DihedralGroup.nat_card]
    ring
  obtain ⟨k, hk, hkcard⟩ := closure_size _ (hm.pow.mul hm) hW hs
  let G := normalClosure {s}
  let j : H →* G := (repeatEmbedding m σ hσ).codRestrict G (repeat_mem hm σ hsize hσ)
  have hj : Function.Injective j := fun _ _ he =>
    repeat_injective m σ hσ (congrArg (fun g : G => (g : W)) he)
  refine ⟨G, inferInstance, inferInstance, j, hj, inferInstance, ⟨k, hk, hkcard⟩, ?_⟩
  exact closure_generator hs k hk hkcard (j c) ((orderOf_injective _ hj c).trans hc)

end Realization

open Realization in
/-- Every solvable group of twice odd order embeds in a solvable group of twice odd
order. The image contains no nontrivial subnormal subgroup of the overgroup.
One of its involutions normally generates that overgroup. -/
theorem sec6_7_realization_proof {H : Type} [Group H] [Finite H]
    (hHsol : Group.IsSolvable H) (m : ℕ) (hm : Odd m) (hcard : Nat.card H = 2 * m) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (ι : H →* G), Function.Injective ι ∧ Group.IsSolvable G ∧
      (∃ k : ℕ, Odd k ∧ Nat.card G = 2 * k) ∧
      (∀ K : Subgroup G, K ≤ ι.range → K.IsSubnormal → K = ⊥) ∧
      (∃ c : H, orderOf c = 2 ∧ ∀ K : Subgroup G, K.IsSubnormal → ι c ∈ K → K = ⊤) := by
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [hcard]; exact dvd_mul_right _ _)
  obtain ⟨T, gT, fT, i, hi, solT, ⟨n, hn, hT⟩, hthin⟩ := first_embedding m hm hcard
  have hic : orderOf (i c) = 2 := (orderOf_injective i hi c).trans hc
  obtain ⟨G, gG, fG, j, hj, solG, hsize, hgen⟩ := second_embedding n hn hT (i c) hic
  refine ⟨G, gG, fG, j.comp i, hj.comp hi, solG, hsize, ?_, ⟨c, hc, hgen⟩⟩
  intro K hle hsn
  have hle' : K.comap j ≤ i.range := by
    intro t ht
    obtain ⟨u, hu⟩ := hle ht
    exact ⟨u, hj hu⟩
  have hb := hthin _ hle' (hsn.comap j)
  refine (Subgroup.eq_bot_iff_forall K).mpr ?_
  intro g hg
  obtain ⟨u, rfl⟩ := hle hg
  have hu : i u ∈ K.comap j := hg
  rw [hb, Subgroup.mem_bot] at hu
  rw [MonoidHom.comp_apply, hu, map_one]

end SFSK
