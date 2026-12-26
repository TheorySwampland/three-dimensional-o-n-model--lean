module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Cover

/-! The overlap of the cutoff vectors costs at most a constant times
the squared chord length; the constant is independent of the cylinder width. -/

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

variable {δ : ℝ}

namespace Cover

variable (p : Cover N δ)

def overlap (x y : Spin N) := ∑ a : p.centers, p.w a x * p.w a y

def loss := (Fintype.card p.centers : ℝ) / (2*(δ/2)^2)

theorem loss_nonneg : 0 ≤ p.loss := by unfold loss; positivity

theorem sum_sq (x : Spin N) : ∑ a : p.centers, p.w a x ^ 2 = 1 := by
  simp only [w_apply,div_pow,← Finset.sum_div,← p.denom_sq x]
  exact div_self (pow_ne_zero _ (p.denom_pos _).ne')

theorem overlap_le (x y : Spin N) : p.overlap x y ≤ 1 := by
  have h (a : p.centers) :
      p.w a x * p.w a y ≤ (p.w a x ^ 2 + p.w a y ^ 2)/2 := by
    linarith only [sq_nonneg (p.w a x-p.w a y)]
  refine (sum_le_sum (s := univ) fun a _ => h a).trans_eq ?_
  rw [← Finset.sum_div, sum_add_distrib, p.sum_sq, p.sum_sq]
  norm_num

theorem overlap_eq (x y : Spin N) :
    p.overlap x y * (p.denom x * p.denom y) = ∑ a : p.centers, p.bump a x * p.bump a y := by
  rw [overlap,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [w_apply,w_apply,div_mul_div_comm,div_mul_cancel₀ _ (mul_ne_zero (p.denom_pos x).ne'
    (p.denom_pos y).ne')]

theorem variation (x y : Spin N) :
    ∑ a : p.centers, (p.bump a x - p.bump a y)^2 ≤
      Fintype.card p.centers * dist x y ^ 2 := by
  refine (sum_le_card_nsmul _ _ (dist x y ^ 2) ?_).trans_eq ?_
  · intro a _
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_max_sub_max_le_abs _ _ 0).trans ?_) _
    rw [sub_sub_sub_cancel_left]
    exact (abs_dist_sub_le _ _ _).trans_eq (dist_comm _ _)
  rw [card_univ,nsmul_eq_mul]

theorem overlap_ge (x y : Spin N) : 1 - p.overlap x y ≤ p.loss * dist x y ^ 2 := by
  have h := p.variation x y
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← p.denom_sq,
    mul_assoc,← mul_sum,← p.overlap_eq] at h
  have h₁ := mul_le_mul (p.denom_le x) (p.denom_le y) (half_pos p.pos).le (p.denom_pos x).le
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (p.overlap_le x y))
  rw [loss,div_mul_eq_mul_div,le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos (half_pos p.pos)))]
  linarith only [h,h₂,sq_nonneg (p.denom x-p.denom y)]

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
