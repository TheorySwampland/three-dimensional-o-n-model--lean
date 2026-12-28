module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluate a common supporting line for the two laws. The two
signs of the slope use opposite bounds on the multiplicative error.
Clipping the lower ratio at zero removes any smallness condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

variable {U V : Finset Site} {F G : Pair} {ε : ℝ}

structure Witness (U V : Finset Site) (F G : Pair) : Prop where
  slope : Test U V F
  intercept : Test U V G
  slope_le : ∀ σ τ, F σ τ ≤ 1
  intercept_le : ∀ σ τ, G σ τ ≤ 1
  support : ∀ σ τ, ∀ t : ℝ, 0 ≤ t → t * F σ τ + G σ τ ≤ (Real.sqrt t - 1)^2

def high (F : Pair) : Pair := fun σ τ => max (F σ τ) 0
def low (F : Pair) : Pair := fun σ τ => max (-F σ τ) 0

theorem high_test (h : Test U V F) : Test U V (high F) := by
  refine ⟨h.continuous.max continuous_const,?_,?_,?_,?_⟩
  · intro τ σ σ' he
    exact congrArg (fun t => max t 0) (h.left τ he)
  · intro σ τ τ' he
    exact congrArg (fun t => max t 0) (h.right σ he)
  · intro σ τ
    rw [high,high,h.neg_left]
  intro σ τ
  rw [high,high,h.neg_right]

theorem low_test (h : Test U V F) : Test U V (low F) := by
  refine ⟨h.continuous.neg.max continuous_const,?_,?_,?_,?_⟩
  · intro τ σ σ' he
    exact congrArg (fun t => max (-t) 0) (h.left τ he)
  · intro σ τ τ' he
    exact congrArg (fun t => max (-t) 0) (h.right σ he)
  · intro σ τ
    rw [low,low,h.neg_left]
  intro σ τ
  rw [low,low,h.neg_right]

theorem high_sub_low (F : Pair) (σ τ : SpinConfiguration 2) :
    high F σ τ - low F σ τ = F σ τ := by
  rcases le_total 0 (F σ τ) with h|h
  · rw [high,low,max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [high,low,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem root_square {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt t - 1)^2 ≤ (t - 1)^2 := by
  have he : t - 1 = (Real.sqrt t - 1) * (Real.sqrt t + 1) := by
    nlinarith only [Real.sq_sqrt ht]
  rw [he,mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀
    (le_add_of_nonneg_left (Real.sqrt_nonneg t)))

theorem Witness.line (h : Witness U V F G) (he : 0 ≤ ε) (σ τ : SpinConfiguration 2) :
    (1+ε) * high F σ τ - max (1-ε) 0 * low F σ τ + G σ τ ≤ ε^2 := by
  rcases le_total 0 (F σ τ) with hf|hf
  · rw [high,low,max_eq_left hf,max_eq_right (neg_nonpos.mpr hf),mul_zero,sub_zero]
    have ht : 0 ≤ 1+ε := by positivity
    exact (h.support σ τ _ ht).trans ((root_square ht).trans_eq (by ring))
  rw [high,low,max_eq_right hf,max_eq_left (neg_nonneg.mpr hf),mul_zero,mul_neg,
    zero_sub,neg_neg]
  have ht : 0 ≤ max (1-ε) 0 := le_max_right ..
  refine (h.support σ τ _ ht).trans ((root_square ht).trans ?_)
  rcases le_total 0 (1-ε) with hh|hh
  · rw [max_eq_left hh]
    exact le_of_eq (by ring)
  rw [max_eq_right hh]
  nlinarith only [hh,sq_nonneg (ε-1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
