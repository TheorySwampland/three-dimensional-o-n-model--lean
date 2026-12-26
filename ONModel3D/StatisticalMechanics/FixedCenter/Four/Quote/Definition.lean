module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence.Result

/-! The pointwise inputs needed from the spin comparison. The same
Gibbs law is used in every coefficient and the density of every record.
See anisotropy/virtual.md (8) and center/weaker.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote

open MeasureTheory Finset Moderate Cost
open Chance (selected source)
open scoped ContDiff

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+} {a b c d : Fin N}
  {H : Space N T → ℝ} {h t κ : ℝ} {r : T → Bool}

abbrev Family (r : T → Bool) := selected r → selected r → (selected r → ℝ) → ℝ

abbrev coef (H : Space N T → ℝ) (b c : Fin N) (h t : ℝ) (r : T → Bool) :=
  Weak.A (selected r) (Record.law H) Sum.inr b c (source h t r)

abbrev cross (H : Space N T → ℝ) (b c d : Fin N) (h t : ℝ) (r : T → Bool) :=
  Weak.Hstar (selected r) (Record.law H) Sum.inr b c d (source h t r)

abbrev dens (H : Space N T → ℝ) (c : Fin N) (r : T → Bool) :=
  Noise.density (selected r) (Record.law H) (signal c)

structure Control (hab : a ≠ b) (H : Space N T → ℝ) (c d : Fin N)
    (h t κ : ℝ) (r : T → Bool) (q : Family r) : Prop where
  ha' : ∀ i x, 0 < coef H b c h t r i x
  hq : ∀ i j, ContDiff ℝ 2 (q i j)
  hL : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ x,
    ∑ i, ∑ j, Divergence.term (q i j) i j ψ x ≤
      dens H c r x * Elliptic.L (dens H c r) (coef H b c h t r) ψ x ^ 2
  diag : ∀ i x, 0 ≤ cross H b c d h t r i i x ∧
    cross H b c d h t r i i x ≤ coef H b c h t r i x ∧
    Price.mix (selected r) (Record.law H) (signal c) (Cost.harmonic hab H univ i) x ≤ q i i x ∧
    κ * Real.exp (-4 * |x i|) * t * coef H b c h t r i x ≤ q i i x
  pair : ∀ i j, i ≠ j → ∀ x, 0 ≤ cross H b c d h t r i j x ∧
    Price.mix (selected r) (Record.law H) (signal c) (plane hab H univ i j) x ≤ q i j x ∧
    t * cross H b c d h t r i j x ≤ q i j x

abbrev Diag (hab : a ≠ b) (H : Space N T → ℝ) (c : Fin N) (h : ℝ) :=
  ∀ i, Price.Input (Record.law H) (signal c) h (Cost.harmonic hab H univ i)
    (mag hab H univ i) (fun _ => 1) (diagTest b i)

abbrev Pair (hab : a ≠ b) (H : Space N T → ℝ) (c d : Fin N) (h : ℝ) :=
  ∀ i j, i ≠ j → Price.Input (Record.law H) (signal c) h (plane hab H univ i j)
    (triple hab H univ i j) (kernel hab H univ i j) (pairTest b d i j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote
end
