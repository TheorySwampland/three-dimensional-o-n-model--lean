module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Action

/-! The spatial part acts on the free algebra and turns the centre
of the affine map attached to a magnetic sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Mark
open Recovery.Letter.Restart.Symmetry (Group3 point_linear point_linear_apply)
open QFTInfra.Foundation (Point)

abbrev Spatial := Recovery.Letter.Restart.Symmetry.Space

variable (s : Spatial)

def spatial := Mark.Group.action ℝ (s,1)

def rotate (q : Sphere) : Sphere := (point_linear s q.1,q.2)

theorem cancel_point (z : Point 2) : point_linear s (point_linear s⁻¹ z) = z := by
  rw [point_linear_apply,point_linear_apply,← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem cancel_sphere (q : Sphere) : rotate s (rotate s⁻¹ q) = q :=
  Prod.ext (cancel_point s q.1) rfl

theorem spatial_token (z : Leg) :
    spatial s (token ℝ z) = token ℝ (point_linear s z.1,z.2) := by
  rw [spatial,Mark.Group.action_token,Mark.Group.letter]
  change algebraMap ℝ ℝ 1 • token ℝ (point_linear s z.1,z.2) = _
  rw [map_one,one_smul]

theorem spatial_cancel (y : Space ℝ) : spatial s (spatial s⁻¹ y) = y := by
  refine token_ext (U := (spatial s).comp (spatial s⁻¹)) (V := AlgHom.id ℝ _) ?_ y
  intro z
  rw [AlgHom.comp_apply,spatial_token,spatial_token]
  exact congrArg (token ℝ) (Prod.ext (cancel_point s z.1) rfl)

theorem spatial_affine (q : Sphere) (y : Space ℝ) :
    spatial s (affine ℝ q y) = affine ℝ (rotate s q) (spatial s y) := by
  refine token_ext (U := (spatial s).comp (affine ℝ q))
    (V := (affine ℝ (rotate s q)).comp (spatial s)) ?_ y
  intro z
  rw [AlgHom.comp_apply,AlgHom.comp_apply,affine_token,spatial_token,spatial_token,affine_token]
  simp only [placeLeg,rotate,map_add,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
