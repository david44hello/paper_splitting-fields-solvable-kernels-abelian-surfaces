-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SFSK.Defs
public import SFSK.Proofs.QuarticFields
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Conditional density via finitely many geometric upper bounds. -/

@[expose] public section
namespace SFSK
open Filter Topology IntermediateField Polynomial

variable {V ι : Type*}

theorem GeometricBound.tendsto_zero {sample : ℕ → Finset V} {P : V → Prop}
    (h : GeometricBound sample P) :
    Tendsto (fun n => proportion (sample n) P) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb', hbound⟩ := h
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun n => hx.trans_le ?_, ?_⟩
  · unfold proportion
    positivity
  · intro y hy
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').eventually_lt_const hy).exists
    have hd : 0 < y - b ^ k := sub_pos.mpr hk
    filter_upwards [hbound k _ (half_pos hd)] with n hn
    exact hn.trans_lt (lt_sub_iff_add_lt'.mp (half_lt_self hd))

private theorem proportion_union_le [Fintype ι] (s : Finset V)
    (bad : V → Prop) (event : ι → V → Prop) (h : ∀ v, bad v → ∃ i, event i v) :
    proportion s bad ≤ ∑ i, proportion s (event i) := by
  classical
  have hsub : s.filter bad ⊆ Finset.univ.biUnion (fun i => s.filter (event i)) := by
    intro v hv
    obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hv
    obtain ⟨i, hi⟩ := h v hb
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hs, hi⟩⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [proportion, div_eq_mul_inv, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

theorem density_one_of_cover [Fintype ι] (sample : ℕ → Finset V)
    (hsize : ∀ᶠ n in atTop, (sample n).Nonempty)
    (good : V → Prop) (event : ι → V → Prop) (hcover : ∀ v, ¬ good v → ∃ i, event i v)
    (hsieve : ∀ i, GeometricBound sample (event i)) :
    Tendsto (fun n => proportion (sample n) good) atTop (𝓝 1) := by
  classical
  have hsum : Tendsto (fun n => ∑ i, proportion (sample n) (event i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := fun i n => proportion (sample n) (event i))
      (a := fun _ => (0 : ℝ)) Finset.univ (fun i _ => (hsieve i).tendsto_zero)
  have hbad := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun n => proportion (sample n) (fun v => ¬ good v))
    tendsto_const_nhds hsum (fun n => by unfold proportion; positivity)
    (fun n => proportion_union_le _ _ event hcover)
  have hlim : Tendsto (fun n => 1 - proportion (sample n) (fun v => ¬ good v)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  apply hlim.congr'
  filter_upwards [hsize] with n hs
  have hn : ((sample n).card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  unfold proportion
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add,
    Finset.card_filter_add_card_filter_not, div_self hn]

/-- Conditional natural density one for the simultaneous splitting degree,
given the geometric Chebotarev bound separately for each nonempty product. -/
theorem thmC_splitting_density_proof {V K : Type*} [Field K] (E : Type*) [Field E] [Algebra K E]
    [CharZero E] [IsAlgClosed E] (r : ℕ) (p : V → Fin r → Component K)
    (sample : ℕ → Finset V) (hsize : ∀ᶠ n in Filter.atTop, (sample n).Nonempty)
    (hsieve : ∀ t : Finset (Fin r × Bool), t.Nonempty →
      GeometricBound sample (fun v ↦ IsSquare (∏ i ∈ t, (p v i.1).radicand i.2))) :
    Filter.Tendsto (fun n ↦ proportion (sample n) (fun v ↦
      Module.finrank K
        (IntermediateField.adjoin K {z : E | ∃ i, Polynomial.aeval z (p v i).poly = 0}) = 4 ^ r))
      Filter.atTop (nhds 1) := by
  classical
  refine density_one_of_cover sample hsize _
    (fun (t : {t : Finset (Fin r × Bool) // t.Nonempty}) v =>
      IsSquare (∏ i ∈ t.val, (p v i.1).radicand i.2)) ?_ (fun t => hsieve t.val t.property)
  intro v hbad
  by_contra hnone
  exact hbad (thmC_simultaneous_splitting_proof E r (p v) (fun t ht h => hnone ⟨⟨t, ht⟩, h⟩))

end SFSK
