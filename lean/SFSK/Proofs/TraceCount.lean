-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Counting `2 × 2` matrices over `ZMod l` by determinant and trace

* Every fibre of the determinant over a nonzero value `d` is in bijection with `SL₂(𝔽_l)` via
  left multiplication by `diag(d, 1)`, and `|SL₂(𝔽_l)| = l (l² - 1)`.
* For a fixed trace `t` and determinant `d`, the matrices `!![a, b; (a (t - a) - d) / b, t - a]`
  with `b ≠ 0` are pairwise distinct, giving at least `l (l - 1)` of them.
-/

@[expose] public section

namespace SFSK

open Matrix Finset

variable {l : ℕ} [Fact l.Prime]

/-- Left multiplication by `diag(d, 1)` scales the determinant by `d`. -/
lemma h8_det_diag_mul (d : ZMod l) (M : Matrix (Fin 2) (Fin 2) (ZMod l)) :
    (diagonal ![d, 1] * M).det = d * M.det := by
  rw [det_mul, det_diagonal, Fin.prod_univ_two]
  simp

/-- `diag(u, 1) * diag(v, 1) * M = M` when `u * v = 1`. -/
lemma h8_diag_cancel (u v : ZMod l) (huv : u * v = 1) (M : Matrix (Fin 2) (Fin 2) (ZMod l)) :
    diagonal ![u, 1] * (diagonal ![v, 1] * M) = M := by
  rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
  have hvec : (fun i => ![u, 1] i * ![v, 1] i) = (fun _ => (1 : ZMod l)) := by
    funext i
    fin_cases i <;> simp [huv]
  rw [hvec, diagonal_one, Matrix.one_mul]

/-- All fibres of the determinant over nonzero values have the same size as `SL₂`. -/
lemma h8_card_det_eq (d : ZMod l) (hd : d ≠ 0) :
    (univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod l) ↦ M.det = d)).card =
      (univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod l) ↦ M.det = 1)).card := by
  symm
  apply Finset.card_nbij' (fun M => diagonal ![d, 1] * M) (fun M => diagonal ![d⁻¹, 1] * M)
  · intro M hM
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hM ⊢
    rw [h8_det_diag_mul, hM, mul_one]
  · intro M hM
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hM ⊢
    rw [h8_det_diag_mul, hM, inv_mul_cancel₀ hd]
  · intro M _
    exact h8_diag_cancel _ _ (inv_mul_cancel₀ hd) M
  · intro M _
    exact h8_diag_cancel _ _ (mul_inv_cancel₀ hd) M

/-- `|SL₂(𝔽_l)| = l (l² - 1)`. -/
lemma h8_card_det_one :
    (univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod l) ↦ M.det = 1)).card = l * (l ^ 2 - 1) := by
  have h1 : (univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod l) ↦ M.det = 1)).card =
      Nat.card (SpecialLinearGroup (Fin 2) (ZMod l)) := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hsq : l ^ 2 - l = l * (l - 1) := by rw [Nat.mul_sub_one, sq]
  rw [h1, card_SL_field, Fin.prod_univ_two, ZMod.card]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  rw [hsq, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega), Nat.mul_comm]

/-- At least `l (l - 1)` matrices have determinant `d` and trace `t`. -/
lemma h8_trace_lower (d t : ZMod l) :
    l * (l - 1) ≤
      (univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod l) ↦ M.det = d ∧ M.trace = t)).card := by
  have hsrc : ((univ : Finset (ZMod l)) ×ˢ (univ.filter (fun b : ZMod l => b ≠ 0))).card =
      l * (l - 1) := by
    rw [card_product, card_univ, ZMod.card, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card]
  rw [← hsrc]
  apply Finset.card_le_card_of_injOn
    (fun p : ZMod l × ZMod l => !![p.1, p.2; (p.1 * (t - p.1) - d) / p.2, t - p.1])
  · intro p hp
    simp only [coe_product, coe_univ, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_univ, Set.mem_ofPred_eq] at hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, det_fin_two_of,
      trace_fin_two_of]
    refine ⟨?_, by ring⟩
    field_simp
    ring
  · intro p _ q _ hpq
    have h00 := congrFun (congrFun hpq 0) 0
    have h01 := congrFun (congrFun hpq 0) 1
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one] at h00 h01
    exact Prod.ext h00 h01

theorem sec5_1c_trace_count_proof (l : ℕ) [Fact l.Prime] (d t : ZMod l) (hd : d ≠ 0) :
    (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod l) ↦ M.det = d)).card = l * (l ^ 2 - 1) ∧
      l * (l - 1) ≤
        (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod l) ↦ M.det = d ∧ M.trace = t)).card :=
  ⟨(h8_card_det_eq d hd).trans h8_card_det_one, h8_trace_lower d t⟩

end SFSK
