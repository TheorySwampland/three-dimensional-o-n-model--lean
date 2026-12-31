module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Mobius.Disc

/-! Uniform bounds on the variation of the centers and radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius

open Metric Real Set
open scoped ComplexConjugate Topology Pointwise

variable {a b k r s t θ α : ℝ} {z w c d : ℂ}

namespace Small

variable (h : Small a b)
include h

theorem center_sum (hc : ‖c‖ ≤ 6) (hr : r ∈ Ioc (0:ℝ) 12) :
    ‖offset a b c r - c‖ ≤ 1/4 := by
  have he : offset a b c r - c = conj ((b:ℂ)*c) * (c-a) - a - r^2*b := by
    rw [offset,map_add,map_one]
    ring
  have h₁ : ‖conj ((b:ℂ)*c)‖ ≤ 1/1000*6 := by
    rw [RCLike.norm_conj,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul h.slope hc (norm_nonneg _) (by norm_num)
  have h₂ : ‖c - a‖ ≤ 6+1/1000 := by
    refine (norm_sub_le _ _).trans (add_le_add hc ?_)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact h.offset_le
  have h₃ : ‖((r:ℂ)^2*b)‖ ≤ 12^2*(1/1000) := by
    rw [norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos hr.1]
    exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 _) h.slope (abs_nonneg _) (by norm_num)
  rw [he]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add (norm_sub_le _ _) h₃) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith only [mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num),h.offset_le]

theorem center_close (hc : ‖c‖ ≤ 6) (hr : r ∈ Ioc (0:ℝ) 12) :
    dist (center a b c r) c ≤ 1 := by
  obtain ⟨hl,hu⟩ := h.scale_bound hc hr
  have hp : 0 < scale b c r := lt_of_lt_of_le (by norm_num) hl
  have hd : ‖(scale b c r:ℂ) - 1‖ ≤ 3/100 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
  have he : center a b c r - c = ((offset a b c r - c) - ((scale b c r:ℂ)-1)*c)/scale b c r := by
    rw [center,eq_div_iff (Complex.ofReal_ne_zero.mpr hp.ne'),sub_mul,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
    ring
  rw [dist_eq_norm,he,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith only [mul_le_mul hd hc (norm_nonneg _) (by norm_num),hl,h.center_sum hc hr]

theorem size_bound (hc : ‖c‖ ≤ 6) (hr : r ∈ Ioc (0:ℝ) 12) :
    95/100*r ≤ size a b c r ∧ size a b c r ≤ 105/100*r := by
  obtain ⟨hl,hu⟩ := h.scale_bound hc hr
  have hp : 0 < scale b c r := lt_of_lt_of_le (by norm_num) hl
  rw [size,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hr.1.le,
    mul_le_mul_of_nonneg_left hu hr.1.le,mul_le_mul_of_nonneg_left h.factor.1 hr.1.le,
    mul_le_mul_of_nonneg_left h.factor.2 hr.1.le,hr.1]

theorem spread (hc : ‖c‖ ≤ 6) (hr : r ∈ Ioc (0:ℝ) 12) (hs : s ∈ Ioc (0:ℝ) 12)
    (hrs : r ≤ s) : s-r ≤ 2*(size a b c s-size a b c r) := by
  have hlo := h.scale_bound hc hr
  have hhi := h.scale_bound hc hs
  have hp : 0 < scale b c s := lt_of_lt_of_le (by norm_num) hhi.1
  have hd : scale b c s ≤ scale b c r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hrs 2) (sq_nonneg b)) _
  have h₁ := div_le_div_of_nonneg_left (mul_pos hs.1 h.pos).le hp hd
  have h₂ : s-r ≤ 2*((s*(1+a*b)-r*(1+a*b))/scale b c r) := by
    rw [← mul_div_assoc,le_div_iff₀ (hp.trans_le hd)]
    linarith only [mul_le_mul_of_nonneg_left hlo.2 (sub_nonneg.mpr hrs),
      mul_le_mul_of_nonneg_left h.factor.1 (sub_nonneg.mpr hrs),hrs]
  rw [sub_div] at h₂
  unfold size
  linarith only [h₁,h₂]

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius
end
