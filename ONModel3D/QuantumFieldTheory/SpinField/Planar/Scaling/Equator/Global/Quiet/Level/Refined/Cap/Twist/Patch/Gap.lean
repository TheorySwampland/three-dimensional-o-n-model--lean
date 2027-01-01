module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A circular angular cut is locally constant away from its two
points on the unit circle. The product of the two chord lengths
is the exact error in the squared distance to its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch

open Set Metric Real
open scoped ComplexConjugate
variable {e z y a b : ℂ} {s R p q u w r d t σ : ℝ}

theorem crossing (hz : ‖z‖ = 1) :
    dist z 1 * dist z (-1) = |dist z Complex.I ^2 - 2| := by
  have he := congrArg (fun t : ℝ => t^2) hz
  rw [Complex.sq_norm,Complex.normSq_apply] at he
  rw [← sq_eq_sq₀ (mul_nonneg dist_nonneg dist_nonneg) (abs_nonneg _),mul_pow,sq_abs]
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  linear_combination (norm := ring) (4*z.im)*he

theorem axial (hz : ‖z‖ = 1) (ha : 8*w ≤ dist z 1)
    (hb : 8*w ≤ dist z (-1)) : 2*w ≤ |dist z Complex.I - √2| := by
  have hv : 8*w ≤ dist z 1 * dist z (-1) := by
    have he : dist (1:ℂ) (-1) = 2 := by norm_num [dist_eq_norm]
    rcases le_total (dist z 1) 1 with h|h
    · exact ha.trans (le_mul_of_one_le_right dist_nonneg
        (by linarith only [he,h,dist_triangle_left (1:ℂ) (-1) z]))
    exact hb.trans (le_mul_of_one_le_left dist_nonneg h)
  have ht : dist z Complex.I ≤ 2 := by
    have he := dist_triangle z 0 Complex.I
    rw [dist_zero_right,dist_zero_left,hz,Complex.norm_I] at he
    linarith only [he]
  have hh : √(2:ℝ) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [crossing hz,show (2:ℝ) = √(2:ℝ)^2 from (sq_sqrt zero_le_two).symm,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg dist_nonneg (sqrt_nonneg _))] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right (show dist z Complex.I + √2 ≤ 4 by
    linarith only [ht,hh]) (abs_nonneg (dist z Complex.I - √2))]

theorem rotated (hz : ‖z‖ = 1) (he : ‖e‖ = 1) (ha : 8*w ≤ dist z e)
    (hb : 8*w ≤ dist z (-e)) : 2*w ≤ |dist z (e*Complex.I) - √2| := by
  have hu : e * conj e = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,he]; simp
  have h₀ : dist (z*conj e) 1 = dist z e := by simpa only [hu] using distance he z e
  have h₁ : dist (z*conj e) (-1) = dist z (-e) := by
    simpa only [neg_mul,hu] using distance he z (-e)
  have h₂ : dist (z*conj e) Complex.I = dist z (e * Complex.I) := by
    simpa only [mul_right_comm e Complex.I,hu,one_mul] using distance he z (e * Complex.I)
  rw [← h₂]
  exact axial ((norm he _).trans hz) (ha.trans_eq h₀.symm) (hb.trans_eq h₁.symm)

theorem constant (hg : 2*w ≤ |dist z e - √2|) (hy : dist y z < 2*w) :
    y ∈ ball e (√2) ↔ z ∈ ball e (√2) := by
  rw [mem_ball,mem_ball]
  obtain ⟨hl,hr⟩ := abs_le.mp (abs_dist_sub_le y z e)
  rcases le_total (dist z e - √2) 0 with h|h
  · rw [abs_of_nonpos h] at hg
    constructor <;> intro <;> linarith
  rw [abs_of_nonneg h] at hg
  constructor <;> intro <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end
