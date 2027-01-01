module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Singleton

/-! The action on an arbitrary sector input is the sum of its
single-support readings, with any common normalization restored. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R C L : ℝ}

namespace Layer

variable {g : Layer V}

open Fusion (Registration Exchange)
variable {h : Layer W}

namespace Combine

variable (c : Combine g h R C L)

theorem apply_zero (b : c.Raw) (x : V) :
    c.derivative 0 x = ∑ i ∈ g.S, c.single i x := by
  rw [c.first_eq b,c.first_sum]
  exact _root_.sum_apply _ _ _

theorem on_sector (b : c.Raw) {V₀ W₀ : Type*} [NormedAddCommGroup V₀]
    [NormedSpace ℝ V₀] [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    (I : V₀ →L[ℝ] V) (J : W₀ →L[ℝ] W) (A : V₀ →L[ℝ] W₀)
    (x : Finset g.X → V₀ →L[ℝ] W₀) (u : ℝ)
    (hi : ∀ i ∈ g.S, ∀ y, J (x i y) = u • c.single i (I y))
    (ha : ∀ y, A y = ∑ i ∈ g.S, x i y) (y : V₀) :
    J (A y) = u • c.derivative 0 (I y) := by
  rw [ha,map_sum,c.apply_zero b,smul_sum]
  exact sum_congr rfl fun i hi' => hi i hi' y

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
