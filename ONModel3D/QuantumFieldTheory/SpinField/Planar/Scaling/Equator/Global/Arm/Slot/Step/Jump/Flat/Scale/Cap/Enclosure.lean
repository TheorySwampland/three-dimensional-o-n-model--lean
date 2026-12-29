module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Patch
import Mathlib.Tactic.Linarith

/-! A tilted edge covers every distant point of the raised portion of
the front. The only loss occurs just below the root and is confined
to a patch of width twice the distance to the end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap

open MeasureTheory Filter Real Set
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner

variable {b N t r p d : ℝ}

private theorem small_cos (hb : b ∈ Ioc (0:ℝ) (1/100)) : 1/2 ≤ cos b := by
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi hb.1.le (by linarith only [pi_gt_three])
    (by linarith only [hb.2,pi_gt_three])

private theorem slope (hb : b ∈ Ioc (0:ℝ) (1/100)) (hd : d ∈ Ioc 0 (b/4)) :
    2 * tan d ≤ tan b := by
  have hc := small_cos (show d ∈ Ioc (0:ℝ) (1/100) from ⟨hd.1,by linarith only [hd.2,hb.2]⟩)
  have h₁ : tan d ≤ 2 * d := by
    rw [tan_eq_sin_div_cos,div_le_iff₀ (by linarith only [hc] : 0 < cos d)]
    linarith only [sin_le hd.1.le,mul_le_mul_of_nonneg_left hc hd.1.le]
  exact le_trans (by linarith only [hd.2,h₁] : 2 * tan d ≤ b)
    (le_tan hb.1.le (by linarith only [hb.2,pi_gt_three]))

private theorem raised (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5))
    (hr : 0 < r) {z : ℂ} (hz : z ∈ view b N t r p) (hy : 0 ≤ z.im) :
    N-p < z.re ∧ z.im < 2*r*tan t := by
  have ht' := tan_pos_of_pos_of_lt_pi_div_two (by linarith only [ht.1] : 0 < t)
    (by linarith only [ht.2,pi_gt_three])
  have h := (lt_max_iff.mp hz.2.1).resolve_left hy.not_gt
  have hx := sub_pos.mp (pos_of_mul_pos_left (hy.trans_lt h) ht'.le)
  have hc := small_cos hb
  have hs := sin_pos_of_pos_of_lt_pi hb.1 (by linarith only [hb.2,pi_gt_three])
  have h₁ := mul_le_mul_of_nonpos_left hc (sub_nonpos.mpr hx.le)
  have h₂ := mul_le_of_le_one_right hr.le (cos_le_one (t-b))
  have h₃ := mul_nonneg hy hs.le
  have h₄ : z.re-(N-p) ≤ 2*r := by linarith only [hz.1,h₁,h₂,h₃]
  exact ⟨hx,h.trans_le (mul_le_mul_of_nonneg_right h₄ ht'.le)⟩

theorem enclosure (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5))
    (hr : 0 < r) (p : ℝ) (hd : d ∈ Ioc 0 (b/4)) :
    ∀ᶠ N in atTop, view b N t r p ⊆ wedge b p d ∪ patch p d := by
  have hd' := tan_pos_of_pos_of_lt_pi_div_two hd.1 (by linarith only [hd.2,hb.2,pi_gt_three])
  have hb' := tan_pos_of_pos_of_lt_pi_div_two hb.1 (by linarith only [hb.2,pi_gt_three])
  filter_upwards [eventually_gt_atTop (p + 2*r*tan t/tan d)] with N hN z hz
  by_cases h : z.im < z.re * tan d
  · exact .inl ⟨h,hz.2.2⟩
  have hy : z.im < 0 := by
    by_contra! hu
    obtain ⟨hx,hv⟩ := raised hb ht hr hz hu
    exact h (hv.trans ((div_lt_iff₀ hd').mp (by linarith only [hN,hx])))
  have hx : z.re < 0 := neg_of_mul_neg_left ((le_of_not_gt h).trans_lt hy) hd'.le
  have h₁ := mul_le_mul_of_nonpos_left (slope hb hd) hx.le
  have h₂ : -2*p ≤ z.re := by
    apply le_of_mul_le_mul_right _ hb'
    linarith only [h₁,le_of_not_gt h,hz.2.2]
  exact .inr ⟨h₂,hx,(mul_le_mul_of_nonneg_right h₂ hd'.le).trans (le_of_not_gt h),hy⟩

theorem exhaust (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5))
    (hr : 0 < r) (p : ℝ) (z : ℂ) (hz : z ∈ wedge b p 0) :
    ∀ᶠ N in atTop, z ∈ view b N t r p := by
  have hc : 0 < cos b := by linarith only [small_cos hb]
  have hct := cos_pos_of_mem_Ioo (show t-b ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [ht.1,hb.2,pi_gt_three],by linarith only [ht.2,hb.1,pi_gt_three]⟩)
  have hs := sin_pos_of_pos_of_lt_pi hb.1 (by linarith only [hb.2,pi_gt_three])
  obtain ⟨hy,hz⟩ := hz
  rw [tan_zero,mul_zero] at hy
  filter_upwards [eventually_gt_atTop (z.re+p)] with N hN
  exact ⟨(mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hct).trans (sub_pos.mpr
    ((mul_neg_of_neg_of_pos hy hs).trans (mul_pos (by linarith only [hN]) hc))),
    hy.trans_le (le_max_left _ _),hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap
end
