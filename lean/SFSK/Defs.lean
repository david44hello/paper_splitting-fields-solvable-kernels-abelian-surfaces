-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Definitions

The objects of the paper used in the formalized statements.

* `chebC u m`: the symmetric trace character `C_m` of the paper evaluated at `u` in any commutative
  ring: `C_0 = 1`, `C_1 = u`, `C_{m+2} = u C_{m+1} - C_m`. For a determinant-one binary with trace
  `u` this is the trace of its `m`-th symmetric power. For `sin θ ≠ 0`, `C_m(2 cos θ) = sin((m+1)θ)/sin θ`.
* `chebU m x = U_m(x / 2)`: the same character as a real function of the trace `x`.
* `IsTwoPart x y`: `y` is the two-primary part `x₂` of `x` (§6.1): a power of `x` of two-power
  order whose cofactor `x y⁻¹` has odd order.
* `subnormalClosure Q a`: `S_Q(a)`, the smallest subnormal subgroup of `Q` containing `a` (§6.1),
  as the intersection of all subnormal subgroups of `Q` containing `a`.
* `partExp G₀ x`: the index `d = [⟨x⟩ : ⟨x⟩ ∩ G₀]` of (6.1) for a subgroup `G₀` of index at most
  two: `1` on the split side `x ∈ G₀` and `2` on the exchanging side.
* `stableClosure G₀ N x y`: the group `A = S_{N⟨a⟩}(a)` of (6.1), with `a = y^d` for the two-primary
  part `y` of `x`.
* `samePart G₀ N x z`: `z` lies in the part `B_x = x A'` of `x` (§6.1(a)).
* `CentralizerTest N`: condition (6.13): `C_{A_y'}(y) = 1` for every two-element `y`, with
  `A_y = S_{N⟨y⟩}(y)`.
* `blockPerm σ τ`, `blockSwap`: the pair `(σ, τ) ∈ S₄ × S₄` and the swap of the two factors, as
  permutations of `Fin 2 × Fin 4`, generating the wreath product `S₄ ≀ C₂` of §6.6(c).
* `Qstar t W s J`: the polynomial `Q_*` of (B.2), with the sign character value `s` and the value
  `J` of the character `1 + s - V`.
* `Component K`: the arithmetic Frobenius quartic of one surface at one prime (§5.1(b)–(c)): on the
  ordered component the product `(X² - uX + q)(X² - vX + q)` of the two binary quadratics, on the
  exchanging component `X⁴ - aX² + q²`; `Component.radicand` gives its two radicands, `u² - 4q`,
  `v² - 4q` or `a + 2q`, `a - 2q`.
* `proportion s P`: the proportion of a finite sample `s` satisfying `P`.
* `GeometricBound sample P`: the upper density of `P` along the samples is at most `bᵏ` for every
  `k`, for one `b < 1` (the bound `(1 - c)^k` from `k` auxiliary primes in §5.1(b)).
-/

@[expose] public section

namespace SFSK

/-- The symmetric trace character `C_m` evaluated at `u` in a commutative ring:
`C_0 = 1`, `C_1 = u`, `C_{m+2} = u C_{m+1} - C_m`. -/
def chebC {R : Type*} [CommRing R] (u : R) : ℕ → R
  | 0 => 1
  | 1 => u
  | m + 2 => u * chebC u (m + 1) - chebC u m

/-- `chebU m x = U_m(x / 2) = C_m(x)`, the character of `Sym^m` of the standard representation of
`SU(2)` at an element of trace `x ∈ [-2, 2]`. -/
noncomputable def chebU (m : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (x / 2)

variable {G : Type*} [Group G]

/-- `y` is the two-primary part of `x`: a power of `x` of two-power order whose cofactor has odd
order. -/
def IsTwoPart (x y : G) : Prop :=
  y ∈ Subgroup.zpowers x ∧ (∃ k : ℕ, orderOf y = 2 ^ k) ∧ Odd (orderOf (x * y⁻¹))

/-- `S_Q(a)`: the intersection of all subnormal subgroups of `Q` that contain `a`. -/
def subnormalClosure (Q : Subgroup G) (a : G) : Subgroup G :=
  sInf {K : Subgroup G | K ≤ Q ∧ a ∈ K ∧ (K.subgroupOf Q).IsSubnormal}

open Classical in
/-- The index `d = [⟨x⟩ : ⟨x⟩ ∩ G₀]` of (6.1) when `G₀` has index at most two. -/
noncomputable def partExp (G₀ : Subgroup G) (x : G) : ℕ :=
  if x ∈ G₀ then 1 else 2

/-- The group `A = S_{N⟨a⟩}(a)` of (6.1), where `a = y ^ d` and `y` is the two-primary part of `x`. -/
noncomputable def stableClosure (G₀ N : Subgroup G) (x y : G) : Subgroup G :=
  subnormalClosure (N ⊔ Subgroup.zpowers (y ^ partExp G₀ x)) (y ^ partExp G₀ x)

/-- `z` lies in the part `B_x = x A'` of `x` (§6.1(a)): for a two-primary part `y` of `x`,
`x⁻¹ z` lies in the derived group of the group `A` of (6.1). -/
def samePart (G₀ N : Subgroup G) (x z : G) : Prop :=
  ∃ y, IsTwoPart x y ∧ x⁻¹ * z ∈ ⁅stableClosure G₀ N x y, stableClosure G₀ N x y⁆

/-- Condition (6.13): for every two-element `y`, no nonidentity element of the derived group of
`A_y = S_{N⟨y⟩}(y)` commutes with `y`. -/
def CentralizerTest (N : Subgroup G) : Prop :=
  ∀ y : G, (∃ k : ℕ, orderOf y = 2 ^ k) →
    ∀ g ∈ ⁅subnormalClosure (N ⊔ Subgroup.zpowers y) y,
          subnormalClosure (N ⊔ Subgroup.zpowers y) y⁆,
      g * y = y * g → g = 1

/-- The pair `(σ, τ) ∈ S₄ × S₄` acting on `Fin 2 × Fin 4`: `σ` on the first block, `τ` on the
second. -/
def blockPerm (σ τ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 2 × Fin 4) :=
  Equiv.prodShear (Equiv.refl (Fin 2)) (fun b ↦ if b = 0 then σ else τ)

/-- The interchange of the two blocks of `Fin 2 × Fin 4`. -/
def blockSwap : Equiv.Perm (Fin 2 × Fin 4) :=
  Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl (Fin 4))

/-- The polynomial `Q_*` of (B.2) evaluated at `t`, with `W` the trace of the auxiliary binary,
`s` the sign value and `J` the value of `1 + s - V`. -/
def Qstar {R : Type*} [CommRing R] (t W s J : R) : R :=
  (t ^ 2 - W ^ 2) * (t ^ 2 - 2 * (1 + s) * W ^ 2) +
    J * ((2 * W ^ 2 - 2) * t ^ 2 + 3 - 2 * W ^ 2 - W ^ 4)

/-- The polynomial `Q_γ` of (B.6) evaluated at `t`. -/
def Qgamma {R : Type*} [CommRing R] (t W J : R) : R :=
  t ^ 2 + W * t + W ^ 2 - 3 - (3 - J) * (W ^ 2 - 1)

/-- The arithmetic Frobenius quartic of one surface at one prime: ordered (two binary quadratics
with traces `u`, `v` and common norm `q`) or exchanging (`X⁴ - aX² + q²`). -/
inductive Component (K : Type*) where
  | ordered (u v q : K)
  | exchanging (a q : K)

/-- The quartic polynomial of a component. -/
noncomputable def Component.poly {K : Type*} [Field K] : Component K → Polynomial K
  | .ordered u v q => (Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C q) *
      (Polynomial.X ^ 2 - Polynomial.C v * Polynomial.X + Polynomial.C q)
  | .exchanging a q => Polynomial.X ^ 4 - Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C q ^ 2

/-- The two radicands of a component: `u² - 4q`, `v² - 4q` (ordered) or `a + 2q`, `a - 2q`
(exchanging), as in §5.1(b) and (5.1). -/
def Component.radicand {K : Type*} [Field K] : Component K → Bool → K
  | .ordered u _ q, false => u ^ 2 - 4 * q
  | .ordered _ v q, true => v ^ 2 - 4 * q
  | .exchanging a q, false => a + 2 * q
  | .exchanging a q, true => a - 2 * q

/-- The proportion of a finite sample `s` satisfying `P`. -/
noncomputable def proportion {V : Type*} (s : Finset V) (P : V → Prop) : ℝ := by
  classical
  exact ((s.filter P).card : ℝ) / s.card

/-- The upper density of `P` along the samples is at most `b ^ k` for every `k`, for one `b < 1`. -/
def GeometricBound {V : Type*} (sample : ℕ → Finset V) (P : V → Prop) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in Filter.atTop, proportion (sample n) P ≤ b ^ k + ε

end SFSK
