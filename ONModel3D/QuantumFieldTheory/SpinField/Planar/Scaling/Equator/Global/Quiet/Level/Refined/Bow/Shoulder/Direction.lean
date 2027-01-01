module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Curvature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the handedness of the meridian frame. This
selects the polar piece without changing the normal or the
two signed scores. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Biarc
open Tip (bend)
open Terminal (sign face)
open Bow.Fan (Data across)
open scoped RealInnerProductSpace

variable {θ d r b : ℝ}

def oriented (e side : Bool) (d r b : ℝ) : Frame :=
  if side then meridian e d r b else Pivot.backward (meridian e d r b)

theorem oriented_base (e side : Bool) (d r b : ℝ) :
    (oriented e side d r b).base = (meridian e d r b).base := by
  cases side <;> rfl

theorem oriented_score (e side : Bool) (d r b a : ℝ) (y : Space) :
    (oriented e side d r b).score a y = (meridian e d r b).score a y := by
  cases side <;> rfl

theorem oriented_test (h : Data θ d r) (e side : Bool) (b : ℝ) (x : ℂ) :
    ⟪(oriented e side d r b).tangent,scaled θ r x⟫ < 0 ↔ 0 < sign side (across x b) := by
  have he : ⟪(meridian e d r b).tangent,scaled θ r x⟫ =
      -(factor θ r x * across x b) := by
    rw [meridian,Tip.seam_tangent,(projected θ r b x).2]
  cases side
  · change ⟪(Pivot.backward (meridian e d r b)).tangent,_⟫ < 0 ↔ 0 < -across x b
    rw [Pivot.backward_tangent,inner_neg_left,he,neg_neg,
      ← neg_pos,← mul_neg,mul_pos_iff_of_pos_left (factor_pos h x)]
  change ⟪(meridian e d r b).tangent,_⟫ < 0 ↔ 0 < across x b
  rw [he,neg_lt_zero,mul_pos_iff_of_pos_left (factor_pos h x)]

theorem polar_test (h : Data θ d r) (e : Bool) (b : ℝ) (x : ℂ) :
    let A := polar (θ,r) (r+sign e d)
    let v := (meridian e d r b).score (sign e (bend (r+sign e d))) (scaled θ r x)
    (0 < v → x ∈ face e A A) ∧ (v < 0 → x ∉ face e A A) := by
  have hp := (bounded_bend (widths_bound h e).2).1
  have hi : x ∈ polar (θ,r) (r+sign e d) ↔ cos (r+sign e d) < scaled θ r x 0 := by
    change cos _ < Latitude.height 0 0 _ ↔ _
    rw [← height_eq,Tip.altitude,cos_zero,sin_zero,one_mul,zero_mul,add_zero]
    rfl
  dsimp only
  rw [polar_score h]
  cases e
  · simp only [face,Bool.false_eq_true,ite_false,mem_compl_iff,not_not,hi]
    simp only [Terminal.sign,Bool.false_eq_true,ite_false] at hp ⊢
    rw [neg_lt_zero,neg_pos,div_lt_iff₀ hp,zero_mul,div_pos_iff_of_pos_right hp,sub_neg,sub_pos]
    exact ⟨fun he => he.not_gt,id⟩
  simp only [face,ite_true,hi]
  simp only [Terminal.sign,ite_true] at hp ⊢
  rw [div_lt_iff₀ hp,zero_mul,div_pos_iff_of_pos_right hp,sub_neg,sub_pos]
  exact ⟨id,fun he => he.not_gt⟩

theorem chord_error (f : Frame) {a c w : ℝ} {y : Space} (hy : ‖y‖ = 1)
    (ha : |a| ≤ 4) (hc : |c| ≤ 4) (hw : ‖y-f.base‖ ≤ w) :
    |f.score a y - f.score c y| ≤ 10*w^2 := by
  rw [f.score_chord a hy,f.score_chord c hy,sub_sub_sub_cancel_right,← sub_mul,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖y-f.base‖^2 / 2)]
  have hh : |a-c| ≤ 8 := by linarith only [abs_sub a c,ha,hc]
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ‖y-f.base‖^2 / 2),
    pow_le_pow_left₀ (norm_nonneg _) hw 2,sq_nonneg w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
