module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Window
public import UniqueCFT.Selection.Loop.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Weighted control from a moving window

Truncate the nonnegative reading before comparing its smoothed window
with the envelope. The resulting bound is uniform in the truncation,
so Fatou's lemma gives weighted integrability of the original reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side

open UniqueCFT.Selection UniqueCFT.Selection.Loop Filter Real Set MeasureTheory
open scoped Topology

variable {α t w C : ℝ} {Y G : ℝ → ℝ}

private theorem bounded_window (hw : 0 < w) (ha : 0 < α) (hm : Measurable Y)
    (hp : ∀ x, 0 ≤ Y x) (hY : Weighted α Y t) (hg : Weighted α G t)
    (hrow : ∀ x, (∫ s in Icc x (x+w), Y s) ≤ G x) :
    smooth α Y t ≤ (exp (α*w)/w) * smooth α G t := by
  obtain ⟨hi,_⟩ := hY.window ha hm hp hw.le (neg_nonpos.mpr hw.le) le_rfl
  have hl := window_lower ha hY hm hp hw.le (neg_nonpos.mpr hw.le) le_rfl
  rw [sub_zero,neg_mul,exp_neg] at hl
  have hh := hl.trans (integral_mono hi hg (by
    intro v
    refine mul_le_mul_of_nonneg_left ?_ (timeKernel_nonneg ha v)
    dsimp only
    rw [intervalIntegral.integral_comp_add_left,add_zero,intervalIntegral.integral_of_le
      (le_add_of_nonneg_right hw.le),← integral_Icc_eq_integral_Ioc]
    exact hrow _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ exp (α*w)/w))
  exact le_of_eq (by field_simp)

theorem transfer_width (hw : 0 < w) (ha : 0 < α) (hm : Measurable Y) (hp : ∀ x, 0 ≤ Y x)
    (hi : ∀ x, IntegrableOn Y (Icc x (x+w))) (hg : Weighted α G t)
    (hrow : ∀ x, (∫ s in Icc x (x+w), Y s) ≤ G x) :
    Weighted α Y t ∧ smooth α Y t ≤ (exp (α*w)/w) * smooth α G t := by
  let Z (n : ℕ) (x : ℝ) := min (Y x) (n : ℝ)
  let H (n : ℕ) (v : ℝ) := timeKernel α v * Z n (t+v)
  have hz (n : ℕ) (x : ℝ) : 0 ≤ Z n x := le_min (hp _) (Nat.cast_nonneg _)
  have hmz (n : ℕ) : Measurable (Z n) := hm.min measurable_const
  have pos (n : ℕ) (v : ℝ) : 0 ≤ H n v := mul_nonneg (timeKernel_nonneg ha v) (hz n _)
  have hint (n : ℕ) : Integrable (H n) := by
    refine ((kernel_integrable ha).mul_const (n:ℝ)).mono'
      ((measurable_kernel α).mul ((hmz n).comp (measurable_const.add measurable_id))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun v => (Real.norm_of_nonneg (pos n v)).le.trans
      (mul_le_mul_of_nonneg_left (min_le_right ..) (timeKernel_nonneg ha v))
  have hle (n : ℕ) : (∫ v, H n v) ≤ exp (α*w)/w * smooth α G t := by
    refine bounded_window hw ha (hmz n) (hz n) (hint n) hg fun x => ?_
    have hi' : IntegrableOn (Z n) (Icc x (x+w)) :=
      (hi x).mono' (hmz n).aestronglyMeasurable (Eventually.of_forall fun y =>
        (Real.norm_of_nonneg (hz n y)).le.trans (min_le_left ..))
    exact (setIntegral_mono hi' (hi x) fun _ => min_le_left ..).trans (hrow x)
  have hY : Weighted α Y t := by
    refine integrable_of_tendsto (G := H) ?_ (fun n => (hint n).aestronglyMeasurable)
      (lt_of_le_of_lt (liminf_le_of_frequently_le'
        (x := ENNReal.ofReal (exp (α*w)/w * smooth α G t)) ?_) ENNReal.ofReal_lt_top).ne
    · refine Eventually.of_forall fun v => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Y (t+v)))]
        with n hn
      simp only [H,Z,min_eq_left hn]
    refine (Eventually.of_forall fun n => ?_).frequently
    rw [lintegral_eNorm_of_nonneg (pos n),
      ← ofReal_integral_eq_lintegral_ofReal (hint n) (Eventually.of_forall (pos n))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  exact ⟨hY,bounded_window hw ha hm hp hY hg hrow⟩

theorem transfer (ha : 0 < α) (hm : Measurable Y) (hp : ∀ x, 0 ≤ Y x)
    (hi : ∀ x, IntegrableOn Y (Icc x (x+log 2))) (hg : Weighted α G t)
    (hw : ∀ x, (∫ s in Icc x (x+log 2), Y s) ≤ G x) :
    Weighted α Y t ∧ smooth α Y t ≤ (exp (α*log 2)/log 2) * smooth α G t :=
  transfer_width (log_pos one_lt_two) ha hm hp hi hg hw

theorem weighted_of_unit (ha : 0 < α) (hm : Measurable Y) (hp : ∀ x, 0 ≤ Y x)
    (hi : ∀ x, IntegrableOn Y (Icc x (x+1)))
    (hw : ∀ x, (∫ s in Icc x (x+1), Y s) ≤ C * (1+|x|)) : Weighted α Y 0 := by
  have hg : Weighted α (fun x => C * (1+|x|)) 0 := by
    simpa only [Weighted,zero_add,mul_add,mul_one,Pi.add_apply,add_mul,
      mul_assoc,mul_left_comm,mul_comm]
      using ((kernel_integrable ha).add (moment_integrable ha)).const_mul C
  exact (transfer_width zero_lt_one ha hm hp hi hg hw).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side
end
