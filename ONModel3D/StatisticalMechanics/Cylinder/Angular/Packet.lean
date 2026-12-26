module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Tangent
public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Overlap

/-! Compare the sum of the projected Gaussian kernels with the spherical
exponential at the long time and the chord cost at the short time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

open Finset

variable {δ κ A q : ℝ}

theorem chord (x y : Spin N) : dist x y ^ 2 = 2*(1-⟪x.val,y.val⟫_ℝ) := by
  change dist x.val y.val ^ 2 = _
  rw [dist_eq_norm,norm_sub_sq_real,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere]
  ring

namespace Cover

variable (p : Cover N δ)

def packet (a : p.centers) (A q : ℝ) (x y : Spin N) :=
  p.w a x * p.w a y *
    Real.exp (-(‖project a.val A x - project a.val A y‖^2)/(2*q))

def total (A q : ℝ) (x y : Spin N) := ∑ a : p.centers, p.packet a A q x y

theorem packet_le (hA : 0 ≤ A) (hκ : κ = A * (1-δ^2)) (a : p.centers)
    (x y : Spin N) :
    p.packet a A 1 x y ≤ p.w a x * p.w a y * Real.exp (κ * (⟪x.val,y.val⟫_ℝ-1)) := by
  by_cases hx : p.w a x = 0
  · simp [packet,hx]
  by_cases hy : p.w a y = 0
  · simp [packet,hy]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (p.w_nonneg a x) (p.w_nonneg a y))
  have he := project_ge a.val x y hA (p.w_near a hx) (p.w_near a hy)
  rw [← hκ,chord] at he
  rw [Real.exp_le_exp]
  linarith only [he]

theorem total_le (hA : 0 ≤ A) (hκ : κ = A * (1-δ^2)) (x y : Spin N) :
    p.total A 1 x y ≤ Real.exp (κ*(⟪x.val,y.val⟫_ℝ-1)) := by
  refine (sum_le_sum (s := univ) fun a _ => p.packet_le hA hκ a x y).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (p.overlap_le x y)

theorem packet_ge (hA : 0 ≤ A) (hq : 0 < q) (a : p.centers) (x y : Spin N) :
    p.w a x * p.w a y * (1 - A/(2*q)*dist x y^2) ≤ p.packet a A q x y := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (p.w_nonneg a x) (p.w_nonneg a y))
  refine le_trans ?_ (Real.add_one_le_exp _)
  have h := div_le_div_of_nonneg_right (project_le a.val x y hA) (mul_pos two_pos hq).le
  rw [← div_mul_eq_mul_div] at h
  rw [neg_div]
  linarith only [h]

theorem total_ge (hA : 0 ≤ A) (hq : 0 < q) (x y : Spin N) :
    1 - p.total A q x y ≤ (p.loss + A/(2*q)) * dist x y^2 := by
  have h := sum_le_sum (s := univ) (fun a _ => p.packet_ge hA hq a x y)
  rw [← sum_mul] at h
  change p.overlap x y * _ ≤ p.total A q x y at h
  have h₁ := mul_le_mul_of_nonneg_right (p.overlap_le x y)
    (show 0 ≤ A/(2*q)*dist x y ^ 2 by positivity)
  linarith only [h,h₁,p.overlap_ge x y]

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
