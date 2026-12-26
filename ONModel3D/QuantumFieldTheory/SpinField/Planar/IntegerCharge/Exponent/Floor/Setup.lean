module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result

/-! A square-summable majorant would force two translated bridges
to have arbitrarily small overlap. The words of the two bridges are
chosen independently before comparing their joint weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian NonGaussian.Bridge Scaling.Collision
open scoped ENNReal

def decay (p : ℝ) (s : Site) : ℝ := (1 + ‖s‖) ^ (-p)

theorem decay_pos (p : ℝ) (s : Site) : 0 < decay p s := by unfold decay; positivity

def cloud (p : ℝ) (a b y : Site) : ℝ := decay p (y - a) + decay p (y - b)

theorem cloud_pos (p : ℝ) (a b y : Site) : 0 < cloud p a b y :=
  add_pos (decay_pos ..) (decay_pos ..)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

def hit (g : Bridge.Graph I E) (a b x : I) : ℝ≥0∞ :=
  ∑' u : List I, if x ∈ u then ordinary g 1 a b u else 0

def disjointMass (g : Bridge.Graph I E) (a b c d : I) : ℝ≥0∞ :=
  ∑' u : List I, ∑' v : List I, if ∀ x ∈ u, x ∉ v then
    ordinary g 1 a b u * ordinary g 1 c d v else 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
end
