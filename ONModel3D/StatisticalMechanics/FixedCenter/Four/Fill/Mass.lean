module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Region
import Mathlib.Tactic

/-! The independent centered Gaussians have a positive mass below a
fixed cutoff. Its logarithm pays for the normalization at each newly
drawn center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {I : Finset E} {β K R Δ : ℝ} {m : ℕ}

theorem mass_pos (hβ : 0 < β) (hK : 0 < K) : 0 < mass β K := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [Normal.gauss_eq hβ]
  intro hz
  have h := (withDensity_apply_eq_zero
    (Normal.continuous_pdf_right β 0).measurable.ennreal_ofReal).mp hz
  have h0 : volume (Metric.closedBall (0 : ℂ) K) = 0 := by
    refine measure_mono_null ?_ h
    intro z hZ
    exact ⟨(ENNReal.ofReal_pos.mpr (Normal.pdf_pos hβ 0 z)).ne', by
      simpa only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using hZ⟩
  exact (Metric.measure_closedBall_pos volume (0 : ℂ) hK).ne' h0

theorem mass_mono (β : ℝ) {L : ℝ} (h : L ≤ K) : mass β L ≤ mass β K :=
  measureReal_mono fun _ hx => le_trans hx h

theorem normalizer_le (hβ : 0 < β) (hK : 1 ≤ K) :
    (mass β K)⁻¹ ≤ Real.exp |Real.log (mass β 1)| := by
  have h := mass_pos hβ one_pos
  refine (inv_anti₀ h (mass_mono β hK)).trans ?_
  simpa only [Real.exp_neg, Real.exp_log h] using
    Real.exp_le_exp.mpr (neg_le_abs (Real.log (mass β 1)))

omit [DecidableEq E] in
theorem measurable_weight (β K : ℝ) (I : Finset E) :
    Measurable (weight β K I) := by
  exact Finset.measurable_prod _ fun j _ =>
    Measurable.ite (measurableSet_le (measurable_pi_apply j).norm measurable_const)
      measurable_const measurable_const

omit [DecidableEq E] in
theorem weight_nonneg (β K : ℝ) (I : Finset E) (C : Center E → ℂ) :
    0 ≤ weight β K I C := by
  refine prod_nonneg fun i _ => ?_
  split_ifs
  exacts [inv_nonneg.mpr measureReal_nonneg, le_rfl]

omit [DecidableEq E] in
theorem weight_le (hβ : 0 < β) (hK : 1 ≤ K) (I : Finset E) (C : Center E → ℂ) :
    weight β K I C ≤ Real.exp (2 * |Real.log (mass β 1)| * I.card) := by
  have hw (j : Center E) (_ : j ∈ centers I) :
      (if ‖C j‖ ≤ K then (mass β K)⁻¹ else 0) ≤ Real.exp |Real.log (mass β 1)| := by
    split_ifs
    exacts [normalizer_le hβ hK, (Real.exp_pos _).le]
  refine (prod_le_prod₀ (fun j _ => ?_) hw).trans_eq ?_
  · split_ifs
    exacts [inv_nonneg.mpr measureReal_nonneg, le_rfl]
  rw [prod_const, card_centers, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

omit [DecidableEq E] in
theorem weight_support {C : Center E → ℂ} (h : weight β K I C ≠ 0) {j : Center E}
    (hj : j.1 ∈ I) : ‖C j‖ ≤ K := by
  by_contra hn
  exact h (prod_eq_zero ((mem_centers j).mpr hj) (ite_eq_right hn))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
