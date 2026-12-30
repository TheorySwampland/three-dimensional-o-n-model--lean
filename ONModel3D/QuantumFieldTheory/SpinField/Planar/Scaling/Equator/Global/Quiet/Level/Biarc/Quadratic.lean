module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A planar quadratic with scalar leading term has a removable zero
set. This includes degenerate circles and empty sets. A small meridian
rotation takes a prescribed vertical line to such a quadratic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Set Metric Real
open Refined.Latitude (center inverse_pole center_inverse back)
open Refined.Cell (Seam circle)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B C D a q : ℝ}

def quadratic (A B C D : ℝ) := {z : ℂ | A*‖z‖^2 + B*z.re + C*z.im + D = 0}

theorem quadratic_closed (A B C D : ℝ) : IsClosed (quadratic A B C D) :=
  isClosed_eq (by fun_prop) continuous_const

private theorem complete_square (ha : A ≠ 0) (B C : ℝ) (z : ℂ) :
    let y : ℂ := ⟨-B/(2*A),-C/(2*A)⟩
    A*‖z-y‖^2 = A*‖z‖^2 + B*z.re + C*z.im + A*‖y‖^2 := by
  dsimp only
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  field_simp
  ring

theorem quadratic_seam (hM : Seamless M) (ha : A ≠ 0) (B C D : ℝ) :
    Seam M (quadratic A B C D) := by
  let y : ℂ := ⟨-B/(2*A),-C/(2*A)⟩
  let r := ‖y‖^2 - D/A
  have he {z : ℂ} (hz : z ∈ quadratic A B C D) : ‖z-y‖^2 = r := by
    apply mul_left_cancel₀ ha
    have hs : A*‖z-y‖^2 = A*‖z‖^2 + B*z.re + C*z.im + A*‖y‖^2 := complete_square ha B C z
    rw [hs]
    unfold r
    rw [mul_sub,mul_div_cancel₀ _ ha]
    change A*‖z‖^2 + B*z.re + C*z.im + D = 0 at hz
    linarith only [hz]
  by_cases hr : 0 < r
  · refine (circle hM y (sqrt_pos.mpr hr)).mono hM (fun z hz => ?_) (quadratic_closed ..)
    rw [mem_sphere,dist_eq_norm,← he hz,sqrt_sq (norm_nonneg _)]
  refine (circle hM (y+1) one_pos).mono hM (fun z hz => ?_) (quadratic_closed ..)
  have h : z = y := sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith only [he hz,le_of_not_gt hr,sq_nonneg ‖z-y‖]))
  rw [h,mem_sphere,dist_eq_norm,sub_add_cancel_left,norm_neg,norm_one]

theorem center_line {z : ℂ} (hd : 2-q*z ≠ 0) (hz : z.re = a) :
    center q z ∈ quadratic (q*(2-a*q)) (4-4*q^2-4*a*q) 0 (-8*q-4*a) := by
  let y := center q z
  have hp : 2+q*y ≠ 0 := by
    simpa only [Complex.ofReal_neg,neg_mul,sub_neg_eq_add] using inverse_pole hd
  have hr : (center (-q) y).re = a := (congrArg Complex.re (center_inverse hd)).trans hz
  have hi := congrArg (fun x : ℝ => x * ‖2+q*y‖^2) hr
  have hn := (sq_pos_of_pos (norm_pos_iff.mpr hp)).ne'
  rw [back,Complex.div_re,Complex.normSq_eq_norm_sq,add_mul,div_mul_cancel₀ _ hn,
    div_mul_cancel₀ _ hn] at hi
  change q*(2-a*q)*‖y‖^2 + (4-4*q^2-4*a*q)*y.re + 0*y.im + (-8*q-4*a) = 0
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.re_ofNat,Complex.im_ofNat,
    Complex.ofReal_re,Complex.ofReal_im] at hi ⊢
  linarith only [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
