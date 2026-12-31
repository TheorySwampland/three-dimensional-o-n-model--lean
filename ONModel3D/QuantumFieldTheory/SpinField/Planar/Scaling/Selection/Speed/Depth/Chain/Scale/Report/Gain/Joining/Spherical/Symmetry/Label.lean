module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Label

/-! Act on the finite point labels themselves. Averaging before evaluation gives the same formal combination for every law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Symmetry

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Network.Flow.Cut (Combination evaluate_single label)
open Letter.Packet.Field.Annulus.Symmetry (moved)

variable (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)


def rotateLabel (g : Group3) (x : Combination) : Combination :=
  x.sum fun w a => Finsupp.single (label (moved g w.val)) (a * factor g.2 w.val.label)

theorem action_label (g : Group3) (x : Combination) :
    action s ho g (labels K Δ x) = labels K Δ (rotateLabel g x) := by
  rw [rotateLabel,Finsupp.sum,map_sum]
  change action s ho g (∑ w ∈ x.support, x w • point K Δ w) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul,labels,evaluate_single,point,action_vector,smul_smul]
  rfl

def meanLabel (x : Combination) : Combination :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ g, rotateLabel g x

theorem average_label (x : Combination) :
    average s ho (labels K Δ x) = labels K Δ (meanLabel x) := by
  simp only [average_apply,meanLabel,map_smul,map_sum,action_label]

end Symmetry

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
