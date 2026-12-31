module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Chart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A chart omits exactly the antipodal point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical

variable {p z : Space}

theorem last_identity (hp : ‖p‖ = 1) :
    dist p (-north) ^ 2 = 2 * (1 + p 3) := by
  rw [dist_eq_norm,sub_neg_eq_add,norm_sq]
  have h := norm_sq p
  rw [hp] at h
  simp only [PiLp.add_apply]
  change (p 0 + 0)^2 + (p 1 + 0)^2 + (p 2 + 0)^2 + (p 3+1)^2 = _
  linear_combination -h

theorem coord_denom (hz : ‖z‖ = 1) (hp : ‖p‖ = 1) (h : p ≠ -z) :
    0 < 1 + swing z p 3 := by
  have he : dist (swing z p) (-north) = dist p (-z) := by
    rw [← (swing z).isometry.dist_eq (swing z p) (-north),swing_involutive z,map_neg,swing_north hz]
  have hf := last_identity (((swing z).norm_map p).trans hp)
  rw [he] at hf
  linarith only [hf,pow_pos (dist_pos.mpr h) 2]

theorem unit_coord (hz : ‖z‖ = 1) (hp : ‖p‖ = 1) (h : p ≠ -z) :
    unit (coord z p) = (1 + swing z p 3) / 2 := by
  have hd := coord_denom hz hp h
  have hn := norm_sq (swing z p)
  rw [(swing z).norm_map,hp] at hn
  rw [unit,div_eq_iff (by positivity : 4 + radius (coord z p)^2 ≠ 0),radius_sq]
  change 4 = (1 + swing z p 3) / 2 * (4 +
    ((2 * swing z p 0 / (1 + swing z p 3)) ^ 2 +
      (2 * swing z p 1 / (1 + swing z p 3)) ^ 2 +
      (2 * swing z p 2 / (1 + swing z p 3)) ^ 2))
  field_simp
  nlinarith only [hn]

theorem chart_coord (hz : ‖z‖ = 1) (hp : ‖p‖ = 1) (h : p ≠ -z) :
    chart z (coord z p) = p := by
  have hd := coord_denom hz hp h
  suffices he : stereo (coord z p) = swing z p by rw [chart,he,swing_involutive z]
  ext i
  cases i using Fin.lastCases with
  | last =>
    change stereo (coord z p) 3 = _
    rw [stereo_last,unit_coord hz hp h]
    change _ = swing z p 3
    ring
  | cast i =>
    rw [stereo_apply,unit_coord hz hp h,coord]
    field_simp

theorem chart_ne (hz : ‖z‖ = 1) (x : Point 2) : chart z x ≠ -z := by
  intro he
  have h := congrArg (swing z) he
  rw [chart,swing_involutive z,map_neg,show swing z z = north by
    exact (congrArg (swing z) (swing_north hz).symm).trans (swing_involutive z north)] at h
  have hf := congrArg (fun p : Space => p 3) h
  change stereo x 3 = (-1:ℝ) at hf
  rw [stereo_last] at hf
  linarith only [hf,unit_pos x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
