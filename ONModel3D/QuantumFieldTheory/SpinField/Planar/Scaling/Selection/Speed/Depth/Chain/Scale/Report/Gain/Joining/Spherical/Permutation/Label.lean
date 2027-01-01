module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Projection

/-! The same averaged label computes the signed projection on every moving law. -/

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

namespace Permutation

open Symmetry (rotateLabel meanLabel)

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Network.Flow.Cut (Combination evaluate_single label)
open Letter.Packet.Field.Annulus.Symmetry (moved)

variable (s : Data Q K Δ) (ho : SignedLaw Q)

theorem action_label (g : Group3) (x : Combination) :
    action s ho g (labels K Δ x) = labels K Δ (rotateLabel g x) := by
  rw [rotateLabel,Finsupp.sum,map_sum]
  change action s ho g (∑ w ∈ x.support, x w • point K Δ w) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul,labels,evaluate_single,point,action_vector,smul_smul]
  rfl

theorem average_label (x : Combination) :
    average s ho (labels K Δ x) = labels K Δ (meanLabel x) := by
  simp only [average_apply,meanLabel,map_smul,map_sum,action_label]

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
