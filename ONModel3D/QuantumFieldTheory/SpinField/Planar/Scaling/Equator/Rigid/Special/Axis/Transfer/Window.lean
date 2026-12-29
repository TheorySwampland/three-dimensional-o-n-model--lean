module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Network

/-! Time-axis real test vectors in one translated physical network. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open MeasureTheory Filter Set
open Poisson (transform)
open scoped ContDiff ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Gram, local support and physical angle inputs for the same axial tests. -/
structure Windows (σ : Measure ℝ) (N : ℝ → Network E) (Y : ℝ → (ℝ → ℝ) → E) : Prop where
  gram : ∀ a, ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ContDiff ℝ ∞ g → HasCompactSupport g →
    ⟪Y a f,Y a g⟫_ℂ = ∫ x, conj (transform f x) * transform g x ∂σ
  local_support : ∀ a d : ℝ, 0 < a → 0 < d → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Ioo (-a) d → Y a f ∈ Strip.diamond N a d
  approximants : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ x, g (-x) = g x) → ∀ᶠ L : ℝ in atTop, ∀ᶠ a : ℝ in atTop, Chart (N a) ∧
      Strip.Approximants (N a) (Y a g) (a+L) (∫ x, x * ‖transform g x‖ ^ 2 ∂σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
