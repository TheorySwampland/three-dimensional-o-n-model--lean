module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Score
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stereographic chart with the hemisphere represented by the disk
of radius two. A chord ball away from the omitted point has a uniform
bound in this planar chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Matrix WithLp Metric Real Set
open scoped RealInnerProductSpace

def stereo (z : ℂ) : Space :=
  toLp 2 ![(4-‖z‖^2)/(4+‖z‖^2),4*z.re/(4+‖z‖^2),4*z.im/(4+‖z‖^2)]

theorem stereo_zero (z : ℂ) : stereo z 0 = (4-‖z‖^2)/(4+‖z‖^2) := rfl
theorem stereo_one (z : ℂ) : stereo z 1 = 4*z.re/(4+‖z‖^2) := rfl
theorem stereo_two (z : ℂ) : stereo z 2 = 4*z.im/(4+‖z‖^2) := rfl

theorem stereo_continuous : Continuous stereo := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp only <;> fun_prop (disch := intro x; positivity)

theorem stereo_inner (x : Space) (z : ℂ) :
    ⟪x,stereo z⟫ = (x 0*(4-‖z‖^2) + x 1*(4*z.re) + x 2*(4*z.im))/(4+‖z‖^2) := by
  rw [dot,vec3_dotProduct]
  change x 0*stereo z 0+x 1*stereo z 1+x 2*stereo z 2 = _
  rw [stereo_zero,stereo_one,stereo_two]
  ring

theorem stereo_unit (z : ℂ) : ‖stereo z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,stereo_inner,
    stereo_zero,stereo_one,stereo_two]
  field_simp
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem component (x : Space) (i : Fin 3) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

theorem stereo_bound {x : Space} {z : ℂ} (hx : -(3/4:ℝ) ≤ x 0)
    (hz : ‖stereo z - x‖ ≤ 1/100) : ‖z‖ < 6 := by
  have ht := (abs_le.mp ((component (stereo z - x) 0).trans hz)).1
  change -(1/100:ℝ) ≤ stereo z 0 - x 0 at ht
  rw [stereo_zero] at ht
  have h : -(4/5:ℝ) < (4-‖z‖^2)/(4+‖z‖^2) := by linarith only [ht,hx]
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith only [h]

namespace Frame

variable (f : Frame)

def disk (w : ℝ) : Set ℂ := {z | ‖stereo z - f.base‖ < w}

def cut (p : ℝ × ℝ) (t : ℝ) := stereo ⁻¹' f.panel p t

theorem disk_open (w : ℝ) : IsOpen (f.disk w) :=
  isOpen_lt (stereo_continuous.sub continuous_const).norm continuous_const

theorem cut_open (p : ℝ × ℝ) (t : ℝ) : IsOpen (f.cut p t) :=
  (f.panel_open p t).preimage stereo_continuous

theorem disk_bounded {w : ℝ} (hf : -(3/4:ℝ) ≤ f.base 0) (hw : w ≤ 1/100) :
    Bornology.IsBounded (f.disk w) :=
  (isBounded_ball (x := (0:ℂ)) (r := 6)).subset fun _ hz =>
    mem_ball_zero_iff.mpr (stereo_bound hf (le_trans (le_of_lt hz) hw))

end Frame
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
