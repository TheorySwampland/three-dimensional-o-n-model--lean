module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Reading
public import UniqueCFT.Selection.Loop.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In the shift to the depth of the column the time kernel costs
at most three quarters of its exponent. The extra one-eighth power
of the sector edge absorbs this cost before angular integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side

open MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {α b c t A B : ℝ} {V W : ℝ → ℝ}

theorem price_add (h : Weighted α V t ∧ smooth α V t ≤ A)
    (k : Weighted α W t ∧ smooth α W t ≤ B) :
    Weighted α (fun x => V x + W x) t ∧ smooth α (fun x => V x + W x) t ≤ A + B := by
  refine ⟨h.1.add k.1,?_⟩
  unfold smooth
  simp only [mul_add]
  rw [integral_add h.1 k.1]
  exact add_le_add h.2 k.2

theorem price_scale (hc : 0 ≤ c) (h : Weighted α V t ∧ smooth α V t ≤ A) :
    Weighted α (fun x => c * V x) t ∧ smooth α (fun x => c * V x) t ≤ c * A := by
  refine ⟨h.1.scale c,?_⟩
  unfold smooth
  simp_rw [mul_left_comm (timeKernel α _) c,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 hc

private theorem shifted (ha : 0 < α) (hw : Weighted α V t) (hm : Measurable V)
    (hp : ∀ x, 0 ≤ V x) (u : ℝ) :
    Weighted α (fun x => V (x+u)) t ∧
      smooth α (fun x => V (x+u)) t ≤ exp (α*|u|)*smooth α V t := by
  simpa only [Weighted,smooth,add_right_comm t u] using
    And.intro (hw.shift ha hm u) (hw.shift_le ha hm hp (le_rfl (a := |u|)))

private theorem depth_price (ha : α < 1/64) (hb : b ∈ Ioc 0 1) :
    b^(1/8:ℝ) * exp (α * |delay b|) ≤ exp (α * log 10000) := by
  have h := hb.1
  have hq := rpow_le_one h.le hb.2 (by norm_num : (0:ℝ) ≤ 3/4)
  have hd : delay b ≤ 0 := log_nonpos (by positivity)
    ((div_le_one (by norm_num : (0:ℝ)<10000)).mpr (by linarith only [hq]))
  rw [abs_of_nonpos hd,delay,log_div (by positivity) (by norm_num),log_rpow h,
    rpow_def_of_pos h,← exp_add]
  apply exp_le_exp.mpr
  have hl := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 1/8-α*(3/4) by linarith only [ha]) (log_nonpos h.le hb.2)
  linarith only [hl]

def factor (α : ℝ) := 1 + 2*exp (α*|log (1/1000)|) +
  2*exp (α*log 10000) + 8*exp (α*|log 2|)

theorem factor_pos (α : ℝ) : 0 < factor α := by unfold factor; positivity

theorem shifted_reading (ha : 0 < α) (ha' : α < 1/64) (hb : b ∈ Ioc 0 1)
    (hw : Weighted α V t) (hm : Measurable V) (hp : ∀ s, 0 ≤ V s) :
    Weighted α (reading V b) t ∧ smooth α (reading V b) t ≤
      factor α * (1 + smooth α V t) := by
  have hi : smooth α (fun _ => 1) t ≤ 1 := by
    simp only [smooth,mul_one,kernel_mass ha,le_refl]
  have h : 0 ≤ 2*b^(1/8:ℝ) := mul_nonneg zero_le_two (rpow_nonneg hb.1.le _)
  have hj := price_add (price_add (price_add ⟨weighted_const ha 1 t,hi⟩
    (price_scale h (shifted ha hw hm hp (log (1/1000)))))
    (price_scale h (shifted ha hw hm hp (delay b))))
    (price_scale (by norm_num : (0:ℝ) ≤ 8) (shifted ha hw hm hp (log 2)))
  refine ⟨hj.1,hj.2.trans ?_⟩
  have hv := smooth_nonneg ha hp t
  have h₁ := mul_le_mul_of_nonneg_right
    (rpow_le_one hb.1.le hb.2 (by norm_num : (0:ℝ) ≤ 1/8))
    (mul_nonneg (exp_pos (α*|log (1/1000)|)).le hv)
  have h₂ := mul_le_mul_of_nonneg_right (depth_price ha' hb) hv
  unfold factor
  linarith only [h₁,h₂,hv,exp_pos (α*|log (1/1000)|),exp_pos (α*log 10000),
    exp_pos (α*|log 2|)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side
end
