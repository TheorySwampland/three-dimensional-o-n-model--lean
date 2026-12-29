module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Definition
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rotation sends the two sloping cuts to fixed normal constraints.
The lower arm already lies below the final line when the tip is high
enough. The omitted seam has zero angular mass at each root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {M b N t A r l : ℝ}

def level (t : ℝ) (z : ℂ) := rotation (Circle.exp (-t)) z

theorem level_re (t : ℝ) (z : ℂ) :
    (level t z).re = z.re*cos t + z.im*sin t := by
  simp only [level,rotation_apply,Circle.coe_exp,Complex.mul_re,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg]
  ring

theorem level_im (t : ℝ) (z : ℂ) :
    (level t z).im = z.im*cos t - z.re*sin t := by
  simp only [level,rotation_apply,Circle.coe_exp,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg]
  ring

theorem level_ray (t l : ℝ) : level t (Path.ray t l) = l := by
  apply Complex.ext
  · rw [level_re,Path.ray,Complex.ofReal_re]
    change l*cos t*cos t + l*sin t*sin t = l
    linarith only [congrArg (l * ·) (sin_sq_add_cos_sq t)]
  rw [level_im,Path.ray,Complex.ofReal_im]
  change l*sin t*cos t - l*cos t*sin t = 0
  ring

private theorem reshape (h : 0 < cos (t-b)) (z : ℂ) :
    -r - tan (t-b)*z.im < z.re ↔
      -r*cos (t-b) < (level t z).re*cos b - (level t z).im*sin b := by
  have he : (level t z).re*cos b - (level t z).im*sin b =
      z.re * cos (t-b) + z.im * sin (t-b) := by
    rw [level_re,level_im,cos_sub,sin_sub]
    ring
  rw [he,← mul_lt_mul_iff_left₀ h,sub_mul,tan_eq_sin_div_cos,
    mul_right_comm (_ / _),div_mul_cancel₀ _ h.ne']
  constructor <;> intro hx <;> linarith only [hx]

private theorem roof_iff (hc : 0 < cos t) (z : ℂ) :
    (level t z).im < max 0 (-(level t z).re * tan t) ↔
      z.im < z.re * tan t ∨ z.im < 0 := by
  have ha : (level t z).im * cos t + (level t z).re * sin t = z.im := by
    rw [level_re,level_im]
    linarith only [congrArg (z.im * ·) (sin_sq_add_cos_sq t)]
  rw [lt_max_iff,level_im,tan_eq_sin_div_cos,← mul_div_assoc,lt_div_iff₀ hc,
    ← mul_div_assoc,lt_div_iff₀ hc]
  rw [level_im] at ha
  exact or_congr (sub_neg) (by rw [neg_mul]; constructor <;> intro h <;> linarith only [h,ha])

private theorem tip_iff (hc : 0 < cos b) (z : ℂ) :
    (level t z).im < (N-(level t z).re)*tan b ↔
      z.im*cos (t-b) - z.re*sin (t-b) < N*sin b := by
  rw [level_re,level_im,tan_eq_sin_div_cos,← mul_div_assoc,lt_div_iff₀ hc,
    cos_sub,sin_sub]
  constructor <;> intro h <;> linarith only [h]

theorem chart_iff (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc b (1/5))
    (hr : 0 < r) (hl : r ≤ N*sin b) (z : ℂ) (hz : z.im ≠ 0) :
    level t z ∈ chart b N t r ↔ z ∈ body b N t r := by
  have hπ := pi_gt_three
  have hd : t-b ∈ Ico (0:ℝ) (π/2) :=
    ⟨sub_nonneg.mpr ht.1, by linarith only [hπ,hb.1,ht.2]⟩
  have hct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith only [hπ,hb.1,ht.1],
    by linarith only [hπ,ht.2]⟩
  have hcb : 0 < cos b := cos_pos_of_mem_Ioo
    ⟨by linarith only [hπ,hb.1],by linarith only [hπ,hb.2]⟩
  have hcd : 0 < cos (t-b) := cos_pos_of_mem_Ioo
    ⟨by linarith only [hπ,hd.1],hd.2⟩
  have hk := sin_nonneg_of_nonneg_of_le_pi hd.1 (hd.2.le.trans (half_le_self pi_pos.le))
  have hk' : 0 ≤ tan (t-b) := by rw [tan_eq_sin_div_cos]; exact div_nonneg hk hcd.le
  simp only [chart,body,mem_ofPred_eq,← reshape hcd,roof_iff hct,tip_iff hcb,
    and_iff_left hz]
  refine and_congr_right fun hx => ?_
  constructor
  · rintro ⟨hu,hw⟩
    exact hu.elim (fun hu => .inr ⟨hu,hw⟩) .inl
  rintro (hy|⟨hu,hw⟩)
  · have h₁ : -r < z.re := by
      linarith only [hx,mul_nonpos_of_nonneg_of_nonpos hk' hy.le]
    have h₂ := mul_lt_mul_of_pos_right hy hcd
    have h₃ := mul_le_mul_of_nonneg_right h₁.le hk
    have h₄ := mul_le_of_le_one_right hr.le (sin_le_one (t-b))
    exact ⟨.inr hy,by linarith only [h₂,h₃,h₄,hl]⟩
  exact ⟨.inl hu,hw⟩

theorem read_eq (S : Finset Sweep.Site → ℝ)
    (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc b (1/5)) (hr : 0 < r)
    (hl : r ≤ N*sin b) (l : ℝ) :
    H S b r N t l = inside S (chart b N t r) (l:ℂ) := by
  let D := level t ⁻¹' chart b N t r
  have he (z : ℂ) : rotation (Circle.exp (-t)) z + 0 ∈ chart b N t r ↔ z ∈ D := by
    rw [add_zero]
    exact Iff.rfl
  have hh := inside_motion S _ _ he (Path.ray t l)
  rw [add_zero,← level,level_ray] at hh
  refine Eq.trans ?_ hh.symm
  refine integral_congr_ae ?_
  filter_upwards [ae_avoid_line (Path.ray t l) 0 1 0 (.inr one_ne_zero)] with a ha
  refine lower_congr S fun i hi => (chart_iff hb ht hr hl _ ?_).symm
  simpa only [zero_mul,one_mul,zero_add] using ha i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose
end
