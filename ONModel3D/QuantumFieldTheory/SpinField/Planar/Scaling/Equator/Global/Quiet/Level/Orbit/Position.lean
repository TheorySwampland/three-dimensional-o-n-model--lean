module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the small region containing both pivots the great-circle
map differs from the Euclidean reflection by at most a quadratic
horizontal error. The vertical error is proportional to the width. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Real Set
open scoped ComplexConjugate

variable {p l : ℝ} {z : ℂ}

theorem pole_far (hp : p ∈ Ioc (0:ℝ) 1) : 4 ≤ ‖(pole p:ℂ)‖ := by
  rw [Complex.norm_real,Real.norm_eq_abs,pole,abs_div,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos hp.1,le_div_iff₀ hp.1]
  linarith only [hp.2]

theorem away (hp : p ∈ Ioc (0:ℝ) 1) (hz : ‖z‖ ≤ 1) : z ≠ (pole p:ℂ) :=
  fun he => by rw [he] at hz; linarith only [hz,pole_far hp]

theorem swap_height (hp : p ∈ Ioc (0:ℝ) 1) (hz : ‖z‖ ≤ 1) :
    |(swap p z).im| ≤ 4*|z.im| := by
  have hd := norm_sub_norm_le (pole p:ℂ) z
  rw [norm_sub_rev] at hd
  have hl := pole_far hp
  have h : 0 ≤ ‖(pole p:ℂ)‖ - 1 := by linarith only [hl]
  have hd' : ‖(pole p:ℂ)‖-1 ≤ ‖z-(pole p:ℂ)‖ := by linarith only [hd,hz]
  rw [swap_im,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (4+pole p^2)/‖z-(pole p:ℂ)‖^2)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (away hp hz))))]
  have he : ‖(pole p:ℂ)‖^2 = pole p^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [pow_le_pow_left₀ h hd' 2,he,sq_nonneg (‖(pole p:ℂ)‖-4),hl]

theorem swap_bound (hp : p ∈ Ioc (0:ℝ) 1) (hz : ‖z‖ ≤ 1) :
    ‖swap p z‖ ≤ 2*(p+‖z‖) := by
  let δ := (p:ℂ)*conj z/4
  have hd : ‖δ‖ = p*‖z‖/4 := by
    rw [show δ = (p:ℂ)*conj z/4 from rfl,norm_div,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hp.1.le,Complex.norm_conj]
    norm_num
  have h₁ : 1/2 ≤ ‖1+δ‖ := by
    have ht := norm_sub_norm_le (1:ℂ) (-δ)
    rw [norm_one,norm_neg,sub_neg_eq_add,hd] at ht
    linarith only [ht,mul_le_mul hp.2 hz (norm_nonneg _) zero_le_one]
  have he : swap p z * (1+δ) = (p:ℂ)-conj z := swap_formula hp.1 (away hp hz)
  have hh := norm_sub_le (p:ℂ) (conj z)
  rw [← he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.1.le,Complex.norm_conj] at hh
  linarith only [mul_le_mul_of_nonneg_left h₁ (norm_nonneg (swap p z)),hh]

theorem length_small (hl : l ∈ Ioc 0 limit) : l ≤ 1 := hl.2.trans (by norm_num [limit])

theorem swap_position (hl : l ∈ Ioc 0 limit) (hp : p ∈ Ioc 0 l) (hz : ‖z‖ ≤ l) :
    |(swap p z).re - (p-z.re)| ≤ l/10000 := by
  have hu := length_small hl
  have hp' : p ∈ Ioc (0:ℝ) 1 := ⟨hp.1,hp.2.trans hu⟩
  have hh := swap_bound hp' (hz.trans hu)
  have hi : ‖swap p z‖ ≤ 4*l := by linarith only [hh,hp.2,hz]
  have he : swap p z - ((p:ℂ)-conj z) = -(swap p z * ((p:ℂ)*conj z/4)) := by
    rw [← swap_formula hp.1 (away hp' (hz.trans hu)),mul_add,mul_one,sub_add_cancel_left]
  have hx := Complex.abs_re_le_norm (swap p z - ((p:ℂ)-conj z))
  rw [Complex.sub_re,Complex.sub_re,Complex.ofReal_re,Complex.conj_re,
    he,norm_neg,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.1.le,
    Complex.norm_conj,show ‖(4:ℂ)‖ = 4 by norm_num] at hx
  refine hx.trans ?_
  have hm := mul_le_mul hp.2 hz (norm_nonneg _) hl.1.le
  have hn := mul_le_mul hi (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 4))
    (by have := hp.1; positivity) (by have := hl.1; positivity)
  have ht := hl.2
  unfold limit at ht
  linarith only [hn,mul_le_mul_of_nonneg_left ht (sq_nonneg l),
    mul_le_mul_of_nonneg_left ht hl.1.le,hl.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
