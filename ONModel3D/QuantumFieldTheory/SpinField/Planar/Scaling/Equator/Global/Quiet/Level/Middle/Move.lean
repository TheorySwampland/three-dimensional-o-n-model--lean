module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Longitude rotation moves the anchor, normal, and tangent by
at most the change of angle. In particular all signed heights have
one uniform error bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

def turn (k : ℝ) := Turn.longitude (cos k) (sin k) (cos_sq_add_sin_sq k)

theorem rotate_le {x : Space} (hx : ‖x‖ = 1) (k : ℝ) : ‖(turn k).act x - x‖ ≤ |k| := by
  have hu := (turn k).inner x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx] at hu
  have he := real_inner_self_eq_norm_sq x
  rw [hx,dot,Matrix.vec3_dotProduct] at he
  have hi : ⟪(turn k).act x,x⟫ = cos k + (1-cos k)*(x 0)^2 := by
    rw [dot,Matrix.vec3_dotProduct]
    simp only [turn,Turn.longitude,triple_zero,triple_one,triple_two]
    linear_combination cos k * he
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _),sq_abs,norm_sub_sq_real,hx,hu,hi]
  linarith only [one_sub_sq_div_two_le_cos (x := k),
    mul_nonneg (sub_nonneg.mpr (cos_le_one k)) (sq_nonneg (x 0))]

namespace Axis

variable (a : Axis) (θ r k : ℝ)

theorem rotate : a.frame θ r k = (turn k).frame (a.frame θ r 0) := by
  have hz (x : Space) : (turn 0).act x = x := by
    apply space_ext <;> simp [turn,Turn.longitude] <;> rfl
  unfold frame
  let f := (Turn.meridian (cos θ) (sin θ) (cos_sq_add_sin_sq θ)).frame
    ((Turn.longitude a.u (-a.v) (by rw [neg_sq,a.unit])).frame
      (meridianFrame (e := 1) (by norm_num) r))
  change (turn k).frame f = (turn k).frame ((turn 0).frame f)
  exact congrArg (turn k).frame (show f = (turn 0).frame f from
    by cases f; simp only [Turn.frame,hz])

theorem drift : ‖(a.frame θ r k).base - (a.old θ r).base‖ ≤ |k| := by
  rw [rotate]
  exact rotate_le (a.old θ r).norm_base k

theorem score_error {y : Space} (hy : ‖y‖ = 1) {s : ℝ} (hs : |s| ≤ 10) :
    |(a.frame θ r k).score s y - (a.old θ r).score s y| ≤ 11*|k| := by
  have hb := abs_real_inner_le_norm ((a.frame θ r k).base - (a.old θ r).base) y
  rw [inner_sub_left,hy,mul_one] at hb
  have hn := abs_real_inner_le_norm ((a.frame θ r k).normal - (a.old θ r).normal) y
  rw [inner_sub_left,hy,mul_one] at hn
  have h : ‖(a.frame θ r k).normal - (a.old θ r).normal‖ ≤ |k| := by
    rw [rotate]
    exact rotate_le (a.old θ r).norm_normal k
  rw [Frame.score_eq,Frame.score_eq]
  have hs' := mul_le_mul hs (hb.trans (a.drift θ r k)) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hs'
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hs').2,(abs_le.mp (hn.trans h)).2],
    by linarith only [(abs_le.mp hs').1,(abs_le.mp (hn.trans h)).1]⟩

theorem tangent_error {y : Space} (hy : ‖y‖ = 1) :
    |coord (a.frame θ r k) y + coord (a.old θ r) y| ≤ |k| := by
  have h := abs_real_inner_le_norm ((a.frame θ r k).tangent - (a.frame θ r 0).tangent) y
  rw [inner_sub_left,hy,mul_one] at h
  rw [old,coord,coord,Pivot.backward_tangent,inner_neg_left,← sub_eq_add_neg]
  refine h.trans ?_
  rw [a.rotate θ r k]
  have he : ((turn k).frame (a.frame θ r 0)).tangent =
      (turn k).act (a.frame θ r 0).tangent := by
    have hh : (a.frame θ r 0).hand = 1 := rfl
    simp only [Frame.tangent,Turn.frame,Turn.oriented,hh,one_smul]
  rw [he]
  exact rotate_le (a.frame θ r 0).norm_tangent k

end Axis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
