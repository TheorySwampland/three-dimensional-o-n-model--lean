module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The local density estimate and planar integrability on a ball
control all negative powers strictly above minus two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Metric
open Four.Normal (pdf gauss)

variable {β v p : ℝ} {a : ℂ}

def core (p : ℝ) : ℂ → ℝ := (ball (0:ℂ) (1/2)).indicator (fun z => ‖z‖ ^ p)

def negative (β p : ℝ) := densityCap β * (∫ z, core p z) + (1/2:ℝ)^p

theorem negative_pos (hβ : 0 < β) (p : ℝ) : 0 < negative β p := by
  have h : 0 ≤ ∫ z, core p z := integral_nonneg fun z =>
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) z
  unfold negative
  exact add_pos_of_nonneg_of_pos (mul_nonneg (densityCap_pos hβ).le h) (by positivity)

theorem integrable_core (hp : -2 < p) : Integrable (core p) := by
  rw [core, integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (α := -p) (C := 1) ?_ ?_ ?_
    (measurable_norm.pow_const p).aestronglyMeasurable
  · norm_num [Complex.finrank_real_complex]
  · rw [Complex.finrank_real_complex]
    push_cast
    linarith
  exact ae_of_all _ fun z => by
    rw [neg_neg, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]

private theorem negative_le (hv : 0 < v) (hp : p ≤ 0)
    (hd : ∀ z ∈ ball (0:ℂ) (1/2), pdf v a z ≤ densityCap β) (z : ℂ) :
    pdf v a z * ‖z‖^p ≤ densityCap β * core p z + (1/2:ℝ)^p * pdf v a z := by
  have hn := (Normal.pdf_pos hv a z).le
  unfold core
  by_cases h : z ∈ ball (0:ℂ) (1/2)
  · rw [Set.indicator_of_mem h]
    exact (mul_le_mul_of_nonneg_right (hd z h) (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (le_add_of_nonneg_right (by positivity))
  rw [Set.indicator_of_notMem h, mul_zero, zero_add, mul_comm]
  rw [mem_ball, dist_zero_right, not_lt] at h
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by norm_num) h hp) hn

theorem negative_moment (hv : 0 < v) (hp : -2 < p) (hp' : p ≤ 0)
    (hd : ∀ z ∈ ball (0:ℂ) (1/2), pdf v a z ≤ densityCap β) :
    Integrable (fun z => ‖z‖^p) (gauss v a) ∧
    (∫ z, ‖z‖^p ∂gauss v a) ≤ negative β p := by
  rw [Normal.integrable_gauss_iff hv, Normal.integral_gauss hv]
  simp only [smul_eq_mul]
  have hi := (integrable_core hp).const_mul (densityCap β)
  have hj := (Normal.integrable_pdf hv a).const_mul ((1/2:ℝ)^p)
  refine comparison ((Normal.continuous_pdf_right _ _).measurable.mul
    (measurable_norm.pow_const p)) (fun z => mul_nonneg
      (Normal.pdf_pos hv a z).le (Real.rpow_nonneg (norm_nonneg _) p))
    (negative_le hv hp' hd) (hi.fun_add hj) ?_
  rw [integral_add hi hj, integral_const_mul, integral_const_mul, Normal.integral_pdf hv, mul_one]
  exact le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end
