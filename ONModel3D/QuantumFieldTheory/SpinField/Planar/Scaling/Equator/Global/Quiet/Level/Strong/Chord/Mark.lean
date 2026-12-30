module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Display
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the unit spherical normal and the exact signed curvature
of a member of the planar pencil. The same circle can be based at
any point on either arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Biarc Matrix WithLp Real Set
open scoped RealInnerProductSpace

variable {p u t : ℝ} {z : ℂ}

def normal (p u : ℝ) : Space :=
  toLp 2 ![-u*(4+p^2)/(4-p^2),0,root p u/(4-p^2)]

theorem base_pos (hp : p ∈ small) : 0 < 4-p^2 := by
  linarith only [pow_le_pow_left₀ hp.1.le (short hp) 2]

theorem normal_sq (hp : p ∈ small) (hu : u ∈ angles) :
    ⟪normal p u,normal p u⟫ = 1+u^2 := by
  have hd := base_pos hp
  rw [dot,vec3_dotProduct]
  change (-u*(4+p^2)/(4-p^2)) * (-u*(4+p^2)/(4-p^2)) + 0*0 +
    (root p u/(4-p^2)) * (root p u/(4-p^2)) = _
  field_simp
  linarith only [root_sq hp hu]

theorem score_value (hp : p ∈ small) (hu : u ∈ angles) (z : ℂ) :
    -u - ⟪normal p u,stereo z⟫ =
      (4*root p u / ((4-p^2)*(4+‖z‖^2))) * value p u z := by
  have hd := base_pos hp
  have hr := root_pos hp hu
  rw [stereo_inner,value,slope]
  change -u - ((-u*(4+p^2)/(4-p^2)) * (4-‖z‖^2) + 0*(4*z.re) +
    (root p u/(4-p^2)) * (4*z.im))/(4+‖z‖^2) = _
  field_simp
  ring

structure Mark (p u : ℝ) (z : ℂ) : Prop where
  size : p ∈ small
  angle : u ∈ angles
  zero : value p u z = 0

namespace Mark

variable (h : Mark p u z)
include h

theorem orthogonal : ⟪normal p u,stereo z⟫ = -u := by
  have he := score_value h.size h.angle z
  rw [h.zero,mul_zero] at he
  exact (sub_eq_zero.mp he).symm

omit h in
theorem base_unit (z : ℂ) : ⟪stereo z,stereo z⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,stereo_unit,one_pow]

theorem normal_unit : ⟪normal p u + u • stereo z,normal p u + u • stereo z⟫ = 1 := by
  have he : ⟪stereo z,normal p u⟫ = -u := by rw [real_inner_comm,h.orthogonal]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    he,base_unit,h.orthogonal,normal_sq h.size h.angle]
  ring

def frame (h' : Mark p u z) (f : Frame) : Frame where
  base := stereo z
  normal := normal p u + u • stereo z
  hand := f.hand
  bb := base_unit _
  nn := h'.normal_unit
  bn := by rw [inner_add_right,real_inner_smul_right,base_unit,real_inner_comm,h'.orthogonal]; ring
  hh := f.hh

theorem pole_eq (f : Frame) : (h.frame f).pole (-u) = normal p u := by
  change normal p u + u • stereo z + (-u) • stereo z = normal p u
  rw [neg_smul,add_neg_cancel_right]

theorem score_eq (f : Frame) (y : ℂ) :
    (h.frame f).score (-u) (stereo y) =
      (4*root p u/((4-p^2)*(4+‖y‖^2))) * value p u y := by
  rw [Frame.score,h.pole_eq,score_value h.size h.angle]

theorem arc_eq (f : Frame) :
    Hinge.arc (h.frame f) (-u) = {y | 0 < value p u y} := by
  have hd := base_pos h.size
  have hr := root_pos h.size h.angle
  ext y
  rw [Hinge.arc,mem_ofPred_eq,h.score_eq,mul_pos_iff_of_pos_left (by positivity)]
  rfl

theorem anchor (f : Frame) (hz : ‖z‖ ≤ 1) : -(3/4:ℝ) ≤ (h.frame f).base 0 := by
  change -(3/4:ℝ) ≤ stereo z 0
  rw [stereo_zero,le_div_iff₀ (by positivity : 0 < 4+‖z‖^2)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2]

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end
