module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Symmetric truncation of a planar reading. Two upper cutoffs give
a uniform error estimate for every reading at a common scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical Filter MeasureTheory Real
open Fan (cap cap_ae cap_le)
open scoped Topology

variable {Q : FieldLaw 2} {X Y : Lp ℝ 2 Q.toMeasure} {σ l : ℝ}

private theorem tame_abs (h : Tame Q.toMeasure rate σ X) (he : ∀ᵐ w ∂Q.toMeasure, |Y w| ≤ |X w|) :
    Tame Q.toMeasure rate σ Y := by
  have hm := Lp.aestronglyMeasurable Y
  have hp : ∀ᵐ w ∂Q.toMeasure,
      exp (rate * (Y w/σ)^2) ≤ exp (rate * (X w/σ)^2) := by
    filter_upwards [he] with w hw
    rw [exp_le_exp,div_pow,div_pow]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sq_le_sq.mpr hw) (sq_nonneg σ)) rate_pos.le
  have hi := h.integrable.mono'
    (continuous_exp.comp_aestronglyMeasurable (((hm.aemeasurable.div_const σ).pow_const 2).const_mul rate
      |>.aestronglyMeasurable))
    (hp.mono fun _ hw => (norm_of_nonneg (exp_pos _).le).trans_le hw)
  exact ⟨hm,hi,(integral_mono_ae hi h.integrable hp).trans h.bound⟩

theorem tame_scale (h : Tame Q.toMeasure rate σ X) (T : ℝ) :
    Tame Q.toMeasure rate ((|T|+1)*σ) (T • X : Lp ℝ 2 Q.toMeasure) := by
  have h₁ : Tame Q.toMeasure rate ((|T|+1)*σ) ((|T|+1) • X : Lp ℝ 2 Q.toMeasure) :=
    (h.const_mul (show |T|+1 ≠ 0 by positivity)).congr (Lp.coeFn_smul (|T|+1) X).symm
  refine tame_abs h₁ ?_
  filter_upwards [Lp.coeFn_smul T X,Lp.coeFn_smul (|T|+1) X] with w hw hw'
  rw [hw,hw',Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ |T|+1 by positivity)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)

theorem tame_neg (h : Tame Q.toMeasure rate σ X) : Tame Q.toMeasure rate σ (-X : Lp ℝ 2 Q.toMeasure) := by
  refine tame_abs h ?_
  filter_upwards [Lp.coeFn_neg X] with w hw
  rw [hw,Pi.neg_apply,abs_neg]

theorem tame_cap (h : Tame Q.toMeasure rate σ X) (hl : 0 ≤ l) :
    Tame Q.toMeasure rate σ (cap hl X) :=
  (h.capped rate_pos hl).congr (cap_ae hl X).symm

def clip (l x : ℝ) := -min (-(min x l)) l

theorem clip_lip (l : ℝ) : LipschitzWith 1 (clip l) :=
  (((LipschitzWith.id.min_const l).neg).min_const l).neg

theorem clip_bound (hl : 0 ≤ l) (x : ℝ) : |clip l x| ≤ l := by
  rw [clip,abs_neg,abs_le]
  exact ⟨le_min (neg_le_neg (min_le_right _ _)) ((neg_nonpos.mpr hl).trans hl),min_le_right _ _⟩

def clipped (hl : 0 ≤ l) (X : Lp ℝ 2 Q.toMeasure) := -cap hl (-cap hl X)

theorem clipped_ae (hl : 0 ≤ l) (X : Lp ℝ 2 Q.toMeasure) :
    ⇑(clipped hl X) =ᵐ[Q.toMeasure] clip l ∘ X := by
  filter_upwards [Lp.coeFn_neg (cap hl (-cap hl X)),cap_ae hl (-cap hl X),
    Lp.coeFn_neg (cap hl X),cap_ae hl X] with w h₁ h₂ h₃ h₄
  rw [clipped,h₁,Pi.neg_apply,h₂,h₃,Pi.neg_apply,h₄]
  rfl

theorem clipped_tame (hl : 0 ≤ l) (h : Tame Q.toMeasure rate σ X) :
    Tame Q.toMeasure rate σ (clipped hl X) :=
  tame_neg (tame_cap (tame_neg (tame_cap h hl)) hl)

theorem clipped_error (hl : 0 ≤ l) (hσ : 0 < σ) (h : Tame Q.toMeasure rate σ X) :
    ‖clipped hl X - X‖ ≤ 4 * exp (σ^2/(2*rate)-l) := by
  have hb := cap_le hl hσ (tame_neg (tame_cap h hl))
  have he : ‖clipped hl X - cap hl X‖ = ‖-cap hl X - cap hl (-cap hl X)‖ := by
    rw [clipped,sub_eq_add_neg,sub_eq_add_neg,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cap hl X) _).trans ?_
  rw [he,norm_sub_rev (cap hl X)]
  linarith only [hb,cap_le hl hσ h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
