module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Uniform.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Rigid

/-! Uniform comparison against the canonical mesh representative
uses rigidity with the filter of natural numbers only. The value at
that representative need not converge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Filter NonGaussian Harmonic QFTInfra.Foundation
open Harmonic.Spatial

variable {ι : Type} [Fintype ι] {F : ℕ → (ι → Site) → ℝ} {X : ι → Point 2} {ε : ℝ}

theorem Motion.uniform (h : Motion.{0} F) (hi : Function.Injective X) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, ∀ x : ι → Site,
      (∀ i, dist (point k (x i)) (X i) ≤ δ) → |F k x - F k (index k ∘ X)| ≤ ε := by
  refine uniform_of_lift (X := X) (P := fun k x => |F k x - F k (index k ∘ X)| ≤ ε) ?_
  intro v hv x hx
  filter_upwards [Metric.tendsto_nhds.mp (h.rigid hv hi hx (lift_index hv X)) ε he] with j hj
  rw [Real.dist_eq, sub_zero] at hj
  exact hj.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
