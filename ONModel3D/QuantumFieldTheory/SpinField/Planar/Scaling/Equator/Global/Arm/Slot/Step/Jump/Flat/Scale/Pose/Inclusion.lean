module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Read
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the three cuts in a single horizontal coordinate system.
The first inclusion uses the height of the translated left corner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {M b N t A r l : ℝ}

private theorem height (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5))
    {x y : ℝ} (hw : -r*cos (t-b) < x*cos b - y*sin b) (hy : y < -x * tan t) :
    y < r * sin t := by
  have hct : 0 < cos t := cos_pos_of_mem_Ioo
    ⟨by linarith only [ht.1,pi_gt_three],by linarith only [ht.2,pi_gt_three]⟩
  have hcb : 0 < cos b := cos_pos_of_mem_Ioo
    ⟨by linarith only [hb.1,pi_gt_three],by linarith only [hb.2,pi_gt_three]⟩
  have hcd : 0 < cos (t-b) := cos_pos_of_mem_Ioo
    ⟨by linarith only [ht.1,hb.2,pi_gt_three],by linarith only [ht.2,hb.1,pi_gt_three]⟩
  have hst := sin_pos_of_pos_of_lt_pi (by linarith only [ht.1] : 0 < t)
    (by linarith only [ht.2,pi_gt_three])
  rw [tan_eq_sin_div_cos,← mul_div_assoc,lt_div_iff₀ hct] at hy
  apply lt_of_mul_lt_mul_right _ hcd.le
  rw [cos_sub] at hw ⊢
  linarith only [mul_lt_mul_of_pos_right hw hst,mul_lt_mul_of_pos_right hy hcb]

theorem small_subset (hA : 0 < A) (hb : b ∈ Ioc (0:ℝ) (1/100))
    (ht : t ∈ Icc (1/10:ℝ) (1/5)) :
    chart b (N+A/2) t (b*A) ⊆ (fun z => z + -↑(A/2:ℝ)) ⁻¹' chart b N b A := by
  intro z hz
  obtain ⟨hw,hy,hz'⟩ := hz
  have hp : b < π/2 := by linarith only [hb.2,pi_gt_three]
  have htan := (lt_tan hb.1 hp).le
  have ht' : sin t ≤ 1/5 := (sin_le (by linarith only [ht.1])).trans ht.2
  have hfront : -A*cos (b-b) < (z.re + -(A/2))*cos b - z.im*sin b := by
    rw [sub_self,cos_zero]
    have h₁ := mul_le_of_le_one_right (mul_nonneg hb.1.le hA.le) (cos_le_one (t-b))
    have h₂ := mul_le_of_le_one_right (half_pos hA).le (cos_le_one b)
    linarith only [hw,h₁,mul_le_mul_of_nonneg_right hb.2 hA.le,h₂,hA]
  have hroof : z.im < max 0 ((-(z.re + -(A/2))) * tan b) := by
    rw [lt_max_iff] at hy ⊢
    rcases hy with hy|hy
    · exact .inl hy
    rcases lt_or_ge z.im 0 with h|h
    · exact .inl h
    have ht₀ : 0 < tan t := tan_pos_of_pos_of_lt_pi_div_two
      (by linarith only [ht.1]) (by linarith only [ht.2,pi_gt_three])
    have hz₀ : 0 < -z.re := pos_of_mul_pos_left (h.trans_lt hy) ht₀.le
    have h₁ := height hb ht hw hy
    have h₂ := mul_le_mul_of_nonneg_left ht' (mul_nonneg hb.1.le hA.le)
    have h₃ := mul_le_mul (show A/2 ≤ -(z.re+ -(A/2)) by linarith only [hz₀])
      htan hb.1.le (by linarith only [hz₀,hA])
    exact .inr (lt_of_lt_of_le h₁ (by linarith only [h₂,h₃,mul_pos hb.1 hA]))
  change z + -↑(A/2:ℝ) ∈ chart b N b A
  refine ⟨?_,?_,?_⟩
  · simpa only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,neg_zero,Complex.ofReal_re,Complex.ofReal_im,add_zero] using hfront
  · simpa only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,neg_zero,Complex.ofReal_re,Complex.ofReal_im,add_zero] using hroof
  simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,neg_zero,Complex.ofReal_re,Complex.ofReal_im,add_zero]
  linarith only [hz']

theorem large_subset (hA : 0 < A) (hb : b ∈ Ioc (0:ℝ) (1/100))
    (ht : t ∈ Icc (1/10:ℝ) (1/5)) : chart b N b (2*A) ⊆ chart b N t (4*A) := by
  intro z hz
  obtain ⟨hw,hy,hz'⟩ := hz
  rw [sub_self,cos_zero] at hw
  have he : 1/2 ≤ cos (t-b) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith only [ht.1,hb.2])
      (by linarith only [pi_gt_three]) (by linarith only [pi_gt_three,ht.2,hb.1])
  refine ⟨lt_of_le_of_lt ?_ hw,hy.trans_le ?_,hz'⟩
  · linarith only [mul_le_mul_of_nonneg_left he hA.le]
  rcases le_total z.re 0 with hx | hx
  · exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (tan_lt_tan_of_nonneg_of_lt_pi_div_two hb.1.le
        (by linarith only [ht.2,pi_gt_three]) (by linarith only [ht.1,hb.2])).le
      (neg_nonneg.mpr hx))
  have htan := tan_pos_of_pos_of_lt_pi_div_two hb.1 (by linarith only [hb.2,pi_gt_three])
  exact max_le (le_max_left ..)
    ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) htan.le).trans (le_max_left ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose
end
