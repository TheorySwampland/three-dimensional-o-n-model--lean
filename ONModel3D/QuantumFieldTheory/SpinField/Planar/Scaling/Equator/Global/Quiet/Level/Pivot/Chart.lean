module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A chart at any pivot, using the oriented tangent as the real
axis. Spherical sets can be tested in the same chart as the circle
through the pivot, without resolving the physical rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open scoped RealInnerProductSpace

variable (f : Frame) (y : Space) (z : ℂ)

def chart : Space := f.point (stereo z 0) (stereo z 1) (stereo z 2)

theorem chart_continuous : Continuous (chart f) := by
  have h (i : Fin 3) : Continuous (fun z => stereo z i) :=
    (PiLp.continuous_apply 2 _ i).comp stereo_continuous
  exact (((h 0).smul continuous_const).add ((h 1).smul continuous_const)).add
    ((h 2).smul continuous_const)

theorem chart_base : ⟪f.base,chart f z⟫ = stereo z 0 := by
  simp only [chart,Frame.point,inner_add_right,real_inner_smul_right,f.bb,f.bt,f.bn,
    mul_one,mul_zero,add_zero]

theorem chart_tangent : ⟪f.tangent,chart f z⟫ = stereo z 1 := by
  simp only [chart,Frame.point,inner_add_right,real_inner_smul_right,f.tb,f.tt,f.tn,
    mul_one,mul_zero,add_zero,zero_add]

theorem chart_normal : ⟪f.normal,chart f z⟫ = stereo z 2 := by
  simp only [chart,Frame.point,inner_add_right,real_inner_smul_right,f.nb,f.nt,f.nn,
    mul_one,mul_zero,zero_add]

theorem chart_inner :
    ⟪y,chart f z⟫ = ((4-‖z‖^2)*⟪y,f.base⟫ + 4*z.re*⟪y,f.tangent⟫ +
      4*z.im*⟪y,f.normal⟫) / (4+‖z‖^2) := by
  simp only [chart,Frame.point,inner_add_right,real_inner_smul_right,stereo_zero,
    stereo_one,stereo_two]
  ring

theorem chart_zero : chart f 0 = f.base := by
  simp [chart,Frame.point,stereo_zero,stereo_one,stereo_two]

theorem chart_dist (w : ℂ) : ‖chart f z - chart f w‖ = ‖stereo z - stereo w‖ := by
  have hh (z w : ℂ) : ⟪chart f z,chart f w⟫ = ⟪stereo z,stereo w⟫ := by
    rw [chart,chart,f.point_inner,dot,Matrix.vec3_dotProduct]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,hh]

theorem chart_unit : ‖chart f z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,← f.coordinates,
    chart_base,chart_normal,chart_tangent]
  have h : ⟪stereo z,stereo z⟫ = 1 := by rw [real_inner_self_eq_norm_sq,stereo_unit,one_pow]
  rw [dot,Matrix.vec3_dotProduct] at h
  change stereo z 0*stereo z 0 + stereo z 1*stereo z 1 + stereo z 2*stereo z 2 = 1 at h
  linarith only [h]

theorem chart_close : ‖chart f z-f.base‖ ≤ ‖z‖ := by
  rw [← chart_zero f,chart_dist]
  simpa using Strong.Chord.contract z 0

theorem chart_score (a : ℝ) :
    f.score a (chart f z) = 4/(4+‖z‖^2) * level a 0 z := by
  rw [Frame.score_eq,chart_base,chart_normal,stereo_zero,stereo_two,level,neg_zero,spin_zero]
  field_simp
  ring

theorem axis_tangent : (axis 0).tangent = triple 0 1 0 := by
  apply space_ext <;> simp [axis,Frame.tangent,skew_zero,skew_one,skew_two,north,
    triple_zero,triple_one,triple_two]

theorem axis_chart : chart (axis 0) z = stereo z := by
  rw [chart,Frame.point,axis_tangent]
  apply space_ext <;> simp [axis,north,triple_zero,
    triple_one,triple_two]

theorem identify {x y : Space} (hb : ⟪f.base,x⟫ = ⟪f.base,y⟫)
    (ht : ⟪f.tangent,x⟫ = ⟪f.tangent,y⟫) (hn : ⟪f.normal,x⟫ = ⟪f.normal,y⟫) : x = y := by
  have hh := f.coordinates (x-y)
  rw [inner_sub_right,inner_sub_right,inner_sub_right,hb,ht,hn,sub_self,sub_self,sub_self,
    real_inner_self_eq_norm_sq] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hh.symm)))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {f} {z}

theorem move_chart (m : Frame.Move G ξ (axis 0) f)
    (hz : z ∈ (axis 0).disk (1/100)) : stereo (m.send z) = chart f z := by
  refine identify f ?_ ?_ ?_
  · rw [m.base _ hz,← axis_chart z,chart_base,chart_base]
  · rw [m.tangent _ hz,← axis_chart z,chart_tangent,chart_tangent]
  rw [m.normal _ hz,← axis_chart z,chart_normal,chart_normal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
