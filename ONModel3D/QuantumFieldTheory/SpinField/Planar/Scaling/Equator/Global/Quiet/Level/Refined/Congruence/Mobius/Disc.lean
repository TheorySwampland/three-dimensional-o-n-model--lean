module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Mobius.Map

/-! Complete the square for the pullback of a Euclidean circle. The denominator stays uniformly positive on the three pencils. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius

open Metric Real Set
open scoped ComplexConjugate Topology Pointwise

variable {a b k r s t θ α : ℝ} {z w c d : ℂ}


def scale (b : ℝ) (c : ℂ) (r : ℝ) := ‖1+b*c‖^2 - r^2*b^2

def offset (a b : ℝ) (c : ℂ) (r : ℝ) : ℂ := conj (1+b*c) * (c-a) - r^2*b

def center (a b : ℝ) (c : ℂ) (r : ℝ) : ℂ := offset a b c r / scale b c r

def size (a b : ℝ) (c : ℂ) (r : ℝ) := r*(1+a*b)/scale b c r

theorem square (a b : ℝ) (c z : ℂ) (r : ℝ) :
    ‖(scale b c r : ℂ)*z-offset a b c r‖^2 - (r*(1+a*b))^2 =
      scale b c r * (‖(1+b*c)*z-(c-a)‖^2-(r*‖1-b*z‖)^2) := by
  simp only [scale,offset,mul_pow,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  simp only [sq,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

namespace Small

variable (h : Small a b)
include h

theorem scale_bound (hc : ‖c‖ ≤ 6) (hr : r ∈ Ioc (0:ℝ) 12) :
    scale b c r ∈ Icc (97/100:ℝ) (103/100) := by
  have hd : 99/100 ≤ ‖1+(b:ℂ)*c‖ ∧ ‖1+(b:ℂ)*c‖ ≤ 101/100 := by
    simpa only [Complex.ofReal_neg,neg_mul,sub_neg_eq_add] using h.neg.denominator hc
  have hl := pow_le_pow_left₀ (by norm_num) hd.1 2
  have hu := pow_le_pow_left₀ (norm_nonneg _) hd.2 2
  have hg := mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 2)
    (pow_le_pow_left₀ (abs_nonneg _) h.slope 2) (sq_nonneg _) (by norm_num)
  rw [sq_abs] at hg
  unfold scale
  exact ⟨by linarith only [hl,hg],by linarith only [hu,mul_nonneg (sq_nonneg r) (sq_nonneg b)]⟩

theorem pull (hc : ‖c‖ ≤ 6) (hr : r ∈ Ioc (0:ℝ) 12) (hz : ‖z‖ ≤ 6) :
    map a b z ∈ ball c r ↔ z ∈ ball (center a b c r) (size a b c r) := by
  have hn := h.regular hz
  have hs : 0 < scale b c r := lt_of_lt_of_le (by norm_num) (h.scale_bound hc hr).1
  have ht : (scale b c r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have he : map a b z - c = ((1+b*c)*z-(c-a))/(1-b*z) := by
    rw [eq_div_iff hn]
    linear_combination h.product hz
  have hf : z - center a b c r = ((scale b c r:ℂ)*z-offset a b c r)/scale b c r := by
    rw [center,eq_div_iff ht,sub_mul,div_mul_cancel₀ _ ht,mul_comm z]
  rw [mem_ball,mem_ball,dist_eq_norm,dist_eq_norm,he,hf,norm_div,norm_div,
    Complex.norm_real,Real.norm_of_nonneg hs.le,size,div_lt_div_iff_of_pos_right hs,
    div_lt_iff₀ (norm_pos_iff.mpr hn),← sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hr.1.le (norm_nonneg _)),
    ← sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hr.1.le h.pos.le)]
  conv_rhs => rw [← sub_neg,square,← mul_zero (scale b c r),mul_lt_mul_iff_right₀ hs,sub_neg]

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius
end
