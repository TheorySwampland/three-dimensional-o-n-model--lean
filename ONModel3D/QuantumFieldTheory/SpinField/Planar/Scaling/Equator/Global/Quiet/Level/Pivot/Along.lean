module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Shift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move along a circle by a signed chord length. The new frame
keeps the support plane exactly. A choice between nearby chords
keeps the second support circular in the new coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Biarc
open scoped RealInnerProductSpace

variable {a b x y d : ℝ} {f : Frame}

structure Along (a x : ℝ) : Prop where
  bend : |a| ≤ 11
  step : |x| ≤ 1/1000

namespace Along

variable (h : Along a x)
include h

theorem side_sq : (side a x)^2 = 1-(1+a^2)*x^2/4 := by
  have ha := pow_le_pow_left₀ (abs_nonneg _) h.bend 2
  have hx := pow_le_pow_left₀ (abs_nonneg _) h.step 2
  rw [sq_abs] at ha hx
  have hi := mul_le_mul (add_le_add (le_refl (1:ℝ)) ha) hx (sq_nonneg x) (by positivity)
  exact Real.sq_sqrt (by linarith only [hi])

theorem side_small : |side a x-1| ≤ 31*x^2 := by
  have ha := pow_le_pow_left₀ (abs_nonneg _) h.bend 2
  rw [sq_abs] at ha
  have hh : side a x ≤ 1 := by
    rw [← sq_le_sq₀ (side_nonneg ..) zero_le_one,h.side_sq]
    linarith only [mul_nonneg (by positivity : 0 ≤ 1+a^2) (sq_nonneg x)]
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith only [h.side_sq,mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_of_le_one_right (side_nonneg a x) hh,sq_nonneg x]

theorem unit (f : Frame) : ⟪f.anchor a x 1,f.anchor a x 1⟫ = 1 := by
  rw [Frame.anchor,Frame.point_inner,one_mul,← sq (x*_),mul_pow,h.side_sq]
  ring

theorem dist (f : Frame) : ‖f.anchor a x 1 - f.base‖ = |x| := by
  rw [norm_sub_rev,← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),sq_abs,norm_sub_sq_real,
    f.norm_base,← real_inner_self_eq_norm_sq,h.unit,f.anchor_base]
  ring

def frame (h : Along a x) (f : Frame) : Frame where
  base := f.anchor a x 1
  normal := f.pole a - a • f.anchor a x 1
  hand := f.hand
  bb := h.unit f
  nn := by
    simp only [inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (f.pole a) (f.anchor a x 1),f.pole_dot,f.anchor_pole,h.unit]
    ring
  bn := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm (f.pole a) (f.anchor a x 1),f.anchor_pole,h.unit]
    ring
  hh := f.hh

theorem same (f : Frame) : Support.based (h.frame f) a = Support.based f a := by
  unfold Support.based
  change Support.mk ((f.pole a - a • f.anchor a x 1)+a • f.anchor a x 1) a = _
  rw [sub_add_cancel]

theorem normal (f : Frame) : ‖(h.frame f).normal-f.normal‖ ≤ 11*|x| := by
  have he : (h.frame f).normal-f.normal = a • (f.base-f.anchor a x 1) := by
    change f.pole a - a • f.anchor a x 1-f.normal = _
    rw [Frame.pole]
    module
  rw [he,norm_smul,Real.norm_eq_abs,norm_sub_rev,h.dist]
  exact mul_le_mul_of_nonneg_right h.bend (abs_nonneg _)

theorem tangent (f : Frame) : ‖(h.frame f).tangent-f.tangent‖ ≤ 12*|x| := by
  have hh : |f.hand| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,f.hh,one_pow]
  let g := h.frame f
  change ‖f.hand • skew g.normal g.base - f.hand • skew f.normal f.base‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,hh,one_mul,skew_sub]
  refine (norm_add_le ..).trans ((add_le_add (norm_skew_le ..) (norm_skew_le ..)).trans ?_)
  rw [g.norm_base,f.norm_normal,mul_one,one_mul]
  exact (add_le_add (h.normal f) (h.dist f).le).trans_eq (by ring)

theorem linear (f : Frame) :
    ‖(h.frame f).base - (f.base + x • f.tangent)‖ ≤ 7*x^2 := by
  have he : (h.frame f).base - (f.base + x • f.tangent) =
      (-(x^2/2)) • f.base + (x*(side a x-1)) • f.tangent + (a*x^2/2) • f.normal := by
    change f.anchor a x 1 - _ = _
    unfold Frame.anchor Frame.point
    module
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,f.norm_base,f.norm_tangent,f.norm_normal,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,abs_of_nonneg
    (by positivity : 0 ≤ x^2/2),abs_mul,abs_div,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul h.step h.side_small (abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_right h.bend (sq_nonneg x),sq_nonneg x]

end Along

def other (a b x : ℝ) := b + (b+(a-b)*x^2/2)

theorem other_radial (h : Along a x) (f : Frame) (b : ℝ) :
    (Support.based f b).radial (h.frame f) = other a b x := by
  change b+⟪f.pole b,f.anchor a x 1⟫ = _
  rw [f.anchor_pole,other]

theorem choose_chord (h : a ≠ b) (y : ℝ) (hd : 0 < d) :
    ∃ x : ℝ, |x-y| ≤ d ∧ other a b x ≠ 0 := by
  by_cases hh : other a b y = 0
  · have hi : ∀ z : ℝ, other a b z = 0 → z^2 = y^2 := by
      intro z hz
      apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      unfold other at hz hh
      linear_combination 2*hz-2*hh
    by_cases hp : other a b (y+d) = 0
    · exact ⟨y-d,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hd],
        fun hm => by linarith only [hi _ hp,hi _ hm,sq_pos_of_pos hd]⟩
    exact ⟨y+d,by rw [add_sub_cancel_left,abs_of_pos hd],hp⟩
  exact ⟨y,by rw [sub_self,abs_zero]; exact hd.le,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
