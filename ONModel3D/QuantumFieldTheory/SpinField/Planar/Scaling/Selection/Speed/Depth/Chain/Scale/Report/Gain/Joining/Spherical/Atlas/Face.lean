module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Flip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! A facet has one chart for all depths. Its inverse coordinates
are uniformly Lipschitz on the projected facet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


abbrev Face := Fin 4 × Bool

def Face.normal (f : Face) : Space := EuclideanSpace.single f.1 (if f.2 then 1 else -1)

theorem Face.normal_norm (f : Face) : ‖f.normal‖ = 1 := by
  unfold normal
  split <;> simp [EuclideanSpace.single,PiLp.norm_single]

theorem swing_last {z : Space} (hz : ‖z‖ = 1) (p : Space) :
    swing z p 3 = ⟪z,p⟫ := by
  have h := (swing z).inner_map_map north (swing z p)
  rw [swing_north hz,swing_involutive z] at h
  rw [h,PiLp.inner_apply,Fin.sum_univ_four]
  simp [north]

namespace Cell

variable {n m : ℕ}

def face (u : Cell n) : Face := (u.1,u.2.1)

theorem alignment (u : Cell n) : 0 < ⟪u.face.normal,u.center⟫ := by
  rw [Face.normal,EuclideanSpace.inner_single_left]
  change 0 < (if u.2.1 then (1:ℝ) else -1) * (‖u.pivot‖⁻¹ * u.pivot u.1)
  rw [fixed]
  have := u.pivot_pos
  split <;> simpa using inv_pos.mpr this

theorem ordinary (u : Cell n) : u.center ≠ -u.face.normal := by
  intro h
  have he := u.alignment
  rw [h,inner_neg_right,real_inner_self_eq_norm_sq,Face.normal_norm] at he
  norm_num at he

theorem recover (u : Cell n) : chart u.face.normal (coord u.face.normal u.center) = u.center :=
  chart_coord u.face.normal_norm u.center_norm u.ordinary

theorem distortion (u : Cell n) : 1/2 ≤ unit (coord u.face.normal u.center) := by
  rw [unit_coord u.face.normal_norm u.center_norm u.ordinary,swing_last u.face.normal_norm]
  linarith only [u.alignment]

theorem lipschitz (u : Cell n) (v : Cell m) (h : u.face = v.face) :
    QFTInfra.Foundation.radius (coord u.face.normal u.center - coord u.face.normal v.center) ≤
      2 * dist u.center v.center := by
  have hv := v.distortion
  have hr := v.recover
  rw [← h] at hv hr
  have he := chart_dist u.face.normal (coord u.face.normal u.center) (coord u.face.normal v.center)
  rw [u.recover,hr] at he
  rw [he,← mul_assoc]
  refine le_mul_of_one_le_left (show 0 ≤ QFTInfra.Foundation.radius _ from Real.sqrt_nonneg _) ?_
  have hh := Real.sqrt_le_sqrt
    (mul_le_mul u.distortion hv (by norm_num) (unit_pos _).le)
  rw [← sq (1/2 : ℝ),Real.sqrt_sq (by norm_num)] at hh
  linarith only [hh]

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
