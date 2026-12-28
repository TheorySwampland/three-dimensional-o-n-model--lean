module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Definition

/-! Distinct magnetic and second-harmonic exponents at the marked
radii. The direction of the ratio bound prevents a loss of charge
between the inner and outer and does not constrain larger radii. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A B)
open Return (Schedule)

structure Wide (α ρ C : ℝ) (β : Band) (i j : ℕ) : Prop where
  separated : i + 10 ≤ j
  inner : Charge.Regular (boxSum (XY.freeState β)) (1+α) C (2^i)
  outer : Charge.Regular (boxSum (XY.freeState β)) (1+α) C (2^j)
  small : Charge.Regular (B (XY.freeState β)) (-ρ) C (2^i)
  large : Charge.Regular (B (XY.freeState β)) (-ρ) C (2^j)
  ratio : A (XY.freeState β) (2^j) * B (XY.freeState β) (2^i) ≤
    C * (A (XY.freeState β) (2^i) * B (XY.freeState β) (2^j))

def WidePairs {D : ℝ} (s : Schedule D) (E : Set ℕ) (α ρ C : ℝ) : Prop :=
  ∀ d : ℕ, 10 ≤ d → ∀ᶠ k in atTop, k ∈ E → k-d ∈ E →
    Wide α ρ C (s.b k) (s.u k - 2 - d) (s.u k - 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
