module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Push

/-! The finite spin average supplies the internal component of
a full motion independently of the spatial covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3 Space Spin)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Turn (Same)

variable {κ A : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    (β : Group3 →* Equiv.Perm A) (U : A → Mass F u)

theorem project (hA : 1 ≤ F.protect)
    (hu : ∀ g a, Same η (Cube.action (motion g) (U (β (motion g) a))) (U a)) :
    Strong β η (Initial.Orbit.project β U) := by
  intro g a
  simp only [Initial.Orbit.project_apply,Pi.smul_apply,Finset.sum_apply,map_smul,map_sum]
  refine Same.smul ?_ _
  intro T ht hp
  rw [map_sum,map_sum]
  refine Fintype.sum_equiv (Equiv.mulRight g.2) _ _ fun t => ?_
  rw [Initial.Orbit.action_apply,Initial.Orbit.action_apply,← Cube.internal,← Cube.internal]
  change T (Cube.action g (Cube.action (1,t) (U (β (1,t) (β g a))))) =
    T (Cube.action (1,t*g.2) (U (β (1,t*g.2) a)))
  rw [combine,← Equiv.Perm.mul_apply,← map_mul,split,← combine,map_mul,Equiv.Perm.mul_apply]
  exact ((hu _ _).push hA ((1,t*g.2) : Group3)⁻¹) T ht hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
