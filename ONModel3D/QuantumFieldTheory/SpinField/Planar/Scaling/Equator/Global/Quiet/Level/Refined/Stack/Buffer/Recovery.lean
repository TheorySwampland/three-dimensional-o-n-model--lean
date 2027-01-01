module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Normal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the unnormalized slope from the curvature up to the
variation of the tilt. This needs no derivative bound for the rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Real Biarc
open Bow.Fan (Chart Steady Wide radialSize)
open Latitude (widths)
open Portal (pitch Tight above)
open Pencil (Band depth)
open scoped RealInnerProductSpace

variable {a u v r s j t m θ : ℝ}

variable {l : ℝ}

private theorem size_lower (r : ℝ) : |r| ≤ size r := by
  rw [← sq_le_sq₀ (abs_nonneg _) (size_positive r).le,sq_abs,size_eq]
  exact le_add_of_nonneg_left zero_le_one

theorem size_diff (r s : ℝ) : |size r-size s| ≤ |r-s| := by
  apply le_of_mul_le_mul_right _ (add_pos (size_positive r) (size_positive s))
  have he : (size r-size s)*(size r+size s) = (r-s)*(r+s) := by
    linarith only [size_eq r,size_eq s]
  have hd := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos (add_pos (size_positive r) (size_positive s))] at hd
  exact hd.le.trans (mul_le_mul_of_nonneg_left
    ((abs_add_le r s).trans (add_le_add (size_lower r) (size_lower s))) (abs_nonneg _))

theorem range (hl : l ∈ Icc (999/1000:ℝ) 1) (hj : |j| ≤ 1/100) (ht : |t| ≤ 4)
    (hm : |m| ≤ 1) : size (side l j t m) ≤ 2 ∧ |curvature l j t m| ≤ 6 := by
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  have h₁ : |side l j t m| ≤ 3/2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hp]
    exact (add_le_add (mul_le_mul ht hj (abs_nonneg _) (by norm_num))
      (mul_le_mul hm hl.2 hp.le zero_le_one)).trans (by norm_num)
  have h₂ : |t*l-m*j| ≤ 6 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hp]
    exact (add_le_add (mul_le_mul ht hl.2 hp.le (by norm_num))
      (mul_le_mul hm hj (abs_nonneg _) zero_le_one)).trans (by norm_num)
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₃
  refine ⟨?_,?_⟩
  · rw [← sq_le_sq₀ (size_positive _).le zero_le_two,size_eq]
    linarith only [h₃]
  rw [curvature,abs_div,abs_neg,abs_of_pos (size_positive _),div_le_iff₀ (size_positive _)]
  have hh : 1 ≤ size (side l j t m) := by
    rw [← sq_le_sq₀ zero_le_one (size_positive _).le,size_eq]
    linarith only [sq_nonneg (side l j t m)]
  linarith only [hh,h₂]

theorem curv_eq (l j t m : ℝ) :
    curvature l j t m * size (side l j t m) = -(t*l-m*j) :=
  div_mul_cancel₀ _ (size_positive _).ne'

theorem recover (hl : l ∈ Icc (999/1000:ℝ) 1) (hj : |j| ≤ 1/100) (ht : |t| ≤ 4)
    (hm : |m| ≤ 1) (hu : |u| ≤ 4) (hv : |v| ≤ 1) :
    |t-u| ≤ 10*|curvature l j t m-curvature l j u v| + 20*|m-v| := by
  let B := size (side l j t m)
  let D := size (side l j u v)
  let b := curvature l j t m
  let d := curvature l j u v
  have hp : 0 < l := lt_of_lt_of_le (by norm_num) hl.1
  have h₁ : |B-D| ≤ |t-u| *(1/100) + |m-v| *1 := by
    refine (size_diff _ _).trans ?_
    rw [show side l j t m - side l j u v = (t-u)*j+(m-v)*l by unfold side; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hp]
    exact add_le_add (mul_le_mul_of_nonneg_left hj (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hl.2 (abs_nonneg _))
  have he : (t-u)*l = (m-v)*j - (b-d)*B - d*(B-D) := by
    unfold b d B D
    linarith only [curv_eq l j t m,curv_eq l j u v]
  have h₂ := (congrArg abs he).le.trans (abs_sub _ _)
  have h₃ := h₂.trans (add_le_add (abs_sub _ _) le_rfl)
  rw [abs_mul,abs_of_pos hp,abs_mul,abs_mul,abs_of_pos (show 0 < B from size_positive _),
    abs_mul d] at h₃
  have hb : B ≤ 2 := (range hl hj ht hm).1
  have hd : |d| ≤ 6 := (range hl hj hu hv).2
  change |t-u| ≤ 10*|b-d| + 20*|m-v|
  linarith only [h₃,mul_le_mul hd h₁ (abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left hj (abs_nonneg (m-v)),
    mul_le_mul_of_nonneg_left hb (abs_nonneg (b-d)),
    mul_le_mul_of_nonneg_left hl.1 (abs_nonneg (t-u)),
    abs_nonneg (t-u),abs_nonneg (b-d),abs_nonneg (m-v)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
