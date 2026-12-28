module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Propagating a small boundary value up a narrow rectangle -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Set Complex Metric Bornology
open scoped Topology Real

/-- The real part of the inner exponential vanishes on the vertical
sides and decays exponentially with the height. -/
def multiplier (k A : ℝ) (z : ℂ) :=
  Complex.exp ((A:ℂ) * Complex.exp ((k:ℂ) * (z*I)))

theorem differentiable_multiplier (k A : ℝ) : Differentiable ℂ (multiplier k A) :=
  ((((differentiable_id.mul_const I).const_mul (k:ℂ)).cexp).const_mul (A:ℂ)).cexp

theorem norm_multiplier (k A : ℝ) (z : ℂ) :
    ‖multiplier k A z‖ = Real.exp (A * (Real.exp (-(k*z.im)) * Real.cos (k*z.re))) := by
  rw [multiplier, norm_exp, re_ofReal_mul, exp_re, re_ofReal_mul, im_ofReal_mul,
    mul_I_re, mul_I_im, mul_neg]

variable {F : ℂ → ℂ} {k A M H w : ℝ}

theorem base_bound (ha : 0 ≤ A) (hm : 0 ≤ M) (z : ℂ) (hz : z.im = 0)
    (hf : ‖F z‖ ≤ Real.exp (-A)) :
    ‖F z * multiplier k A z‖ ≤ Real.exp (M + A * Real.exp (-(k*(2*H)))) := by
  rw [norm_mul, norm_multiplier, hz, mul_zero, neg_zero, Real.exp_zero, one_mul]
  refine (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hm, mul_le_mul_of_nonneg_left (Real.cos_le_one (k*z.re)) ha,
    mul_nonneg ha (Real.exp_pos (-(k*(2*H)))).le]

theorem edge_bound (ha : 0 ≤ A) (hkw : k*w = π/2) (z : ℂ)
    (hz : z.im = 2*H ∨ z.re = -w ∨ z.re = w) (hf : ‖F z‖ ≤ Real.exp M) :
    ‖F z * multiplier k A z‖ ≤ Real.exp (M + A * Real.exp (-(k*(2*H)))) := by
  rw [norm_mul, norm_multiplier]
  refine (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ ha
  rcases hz with he | he | he
  · rw [he]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  · rw [he, mul_neg, Real.cos_neg, hkw, Real.cos_pi_div_two, mul_zero]
    exact (Real.exp_pos _).le
  · rw [he, hkw, Real.cos_pi_div_two, mul_zero]
    exact (Real.exp_pos _).le

theorem rectangle (hw : 0 < w) (hH : 0 < H) (hk : 0 < k) (hkw : k*w = π/2)
    (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hd : DifferentiableOn ℂ F {z : ℂ | |z.re| ≤ w ∧ |z.im| ≤ 2*H})
    (hf : ∀ z : ℂ, |z.re| ≤ w → |z.im| ≤ 2*H → ‖F z‖ ≤ Real.exp M)
    (hb : ∀ x : ℝ, |x| ≤ w → ‖F x‖ ≤ Real.exp (-A))
    {b : ℝ} (h₁ : 0 ≤ b) (h₂ : b ≤ H) :
    ‖F ((b:ℂ)*I)‖ ≤ Real.exp (M - A * (Real.exp (-(k*H)) - Real.exp (-(k*(2*H))))) := by
  let D := Ioo (-w) w ×ℂ Ioo 0 (2*H)
  have hw' := neg_lt_self hw
  have hH' : 0 < 2*H := by positivity
  have hd' : closure D = Icc (-w) w ×ℂ Icc 0 (2*H) := by
    unfold D
    rw [closure_reProdIm, closure_Ioo hw'.ne, closure_Ioo hH'.ne]
  have hsub : closure D ⊆ {z : ℂ | |z.re| ≤ w ∧ |z.im| ≤ 2*H} := by
    rw [hd']
    intro z hz
    exact ⟨abs_le.mpr hz.1, (abs_of_nonneg hz.2.1).trans_le hz.2.2⟩
  have hdiff : DiffContOnCl ℂ (fun z => F z * multiplier k A z) D :=
    ((hd.mono hsub).mul (differentiable_multiplier k A).differentiableOn).diffContOnCl
  have hfront (z : ℂ) (hz : z ∈ frontier D) :
      ‖F z * multiplier k A z‖ ≤ Real.exp (M + A * Real.exp (-(k*(2*H)))) := by
    obtain ⟨hr,hi⟩ := hsub (frontier_subset_closure hz)
    by_cases h : z.im = 0
    · apply base_bound ha hm z h
      have he : (z.re:ℂ) = z := by
        simpa only [h, ofReal_zero, zero_mul, add_zero] using re_add_im z
      simpa only [he] using hb _ hr
    apply edge_bound ha hkw z _ (hf z hr hi)
    unfold D at hz
    rw [frontier_reProdIm, frontier_Ioo hH', frontier_Ioo hw'] at hz
    rcases hz with hz | hz
    · exact Or.inl ((show z.im = 0 ∨ z.im = 2*H from hz.2).resolve_left h)
    · exact Or.inr hz.1
  have hi : (b:ℂ)*I ∈ closure D := by
    rw [hd', mem_reProdIm, mul_I_re, mul_I_im, ofReal_im, ofReal_re, neg_zero]
    exact ⟨⟨by linarith, hw.le⟩, h₁, by linarith⟩
  have he := norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hdiff hfront hi
  rw [norm_mul, norm_multiplier, mul_I_re, mul_I_im, ofReal_im, ofReal_re,
    neg_zero, mul_zero, Real.cos_zero, mul_one] at he
  apply le_of_mul_le_mul_right _ (Real.exp_pos (A * Real.exp (-(k*b))))
  refine he.trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hh := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h₂ hk.le))
  linarith only [mul_le_mul_of_nonneg_left hh ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
