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

instance row_probability (β : ℝ) : IsProbabilityMeasure (row β) := by
  unfold row
  infer_instance

theorem ballMass_lower (β : ℝ) (hK : 0 ≤ K) :
    mass β (K / 2) ^ 2 ≤ ballMass β K := by
  let B := {z : ℂ | ‖z‖ ≤ K / 2}
  let S := Set.univ.pi (fun _ : Bool => B)
  have hs : S ⊆ {z | 0 ≤ K ∧ ‖z true‖ ^ 2 + ‖z false‖ ^ 2 ≤ K ^ 2} := by
    intro z hz
    have h (l : Bool) : ‖z l‖ ≤ K / 2 := hz l (Set.mem_univ _)
    refine ⟨hK,?_⟩
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (h true) 2,
      pow_le_pow_left₀ (norm_nonneg _) (h false) 2, sq_nonneg K]
  refine le_trans (le_of_eq ?_) (measureReal_mono (μ := row β) hs)
  rw [mass, Measure.real, Measure.real, row, Measure.pi_pi, prod_const, card_univ,
    Fintype.card_bool, ENNReal.toReal_pow]

theorem ballMass_pos (hβ : 0 < β) (hK : 0 < K) : 0 < ballMass β K :=
  (sq_pos_of_pos (mass_pos hβ (half_pos hK))).trans_le (ballMass_lower β hK.le)

theorem measurable_ball (K : ℝ) :
    MeasurableSet {z : Bool → ℂ | 0 ≤ K ∧ ‖z true‖ ^ 2 + ‖z false‖ ^ 2 ≤ K ^ 2} := by
  rw [Set.ofPred_and]
  refine MeasurableSet.inter (measurableSet_le measurable_const measurable_const) ?_
  exact measurableSet_le (by fun_prop) measurable_const

theorem measurable_cap (β K : ℝ) : Measurable (cap β K) :=
  Measurable.ite (measurable_ball K) measurable_const measurable_const

theorem cap_nonneg (β K : ℝ) (z : Bool → ℂ) : 0 ≤ cap β K z := by
  unfold cap
  split_ifs
  exacts [inv_nonneg.mpr measureReal_nonneg, le_rfl]

theorem cap_le (hβ : 0 < β) (hK : 1 ≤ K) (z : Bool → ℂ) :
    cap β K z ≤ Real.exp (2 * |Real.log (mass β (1/2))|) := by
  unfold cap
  split_ifs
  · have hp := mass_pos hβ (by norm_num : (0:ℝ) < 1/2)
    have hm := mass_mono β (show 1/2 ≤ K/2 by linarith)
    have hb := (pow_le_pow_left₀ hp.le hm 2).trans (ballMass_lower β (zero_le_one.trans hK))
    refine (inv_anti₀ (sq_pos_of_pos hp) hb).trans ?_
    rw [← inv_pow, two_mul, Real.exp_add, ← sq]
    refine pow_le_pow_left₀ (inv_pos.mpr hp).le ?_ _
    simpa only [Real.exp_neg, Real.exp_log hp] using
      Real.exp_le_exp.mpr (neg_le_abs (Real.log (mass β (1/2))))
  exact (Real.exp_pos _).le

omit [DecidableEq E] in
theorem measurable_weight (β K : ℝ) (I : Finset E) :
    Measurable (weight β K I) :=
  Finset.measurable_prod _ fun e _ =>
    (measurable_cap β K).comp (measurable_pi_iff.mpr fun l => measurable_pi_apply (e,l))

omit [DecidableEq E] in
theorem weight_nonneg (β K : ℝ) (I : Finset E) (C : Center E → ℂ) :
    0 ≤ weight β K I C :=
  prod_nonneg fun _ _ => cap_nonneg _ _ _

omit [DecidableEq E] in
theorem weight_le (hβ : 0 < β) (hK : 1 ≤ K) (I : Finset E) (C : Center E → ℂ) :
    weight β K I C ≤ Real.exp (2 * |Real.log (mass β (1/2))| * I.card) := by
  refine (prod_le_prod₀ (fun e _ => cap_nonneg β K (fun l => C (e,l)))
    (fun _ _ => cap_le hβ hK _)).trans_eq ?_
  rw [prod_const, ← Real.exp_natCast_mul, mul_comm]

omit [DecidableEq E] in
theorem weight_mem {C : Center E → ℂ} (h : weight β K I C ≠ 0) {e : E}
    (he : e ∈ I) : 0 ≤ K ∧ InBall K C e := by
  by_contra hn
  exact h (prod_eq_zero he (show cap β K (fun l => C (e,l)) = 0 from ite_eq_right hn))

omit [DecidableEq E] in
theorem weight_ball {C : Center E → ℂ} (h : weight β K I C ≠ 0) {e : E}
    (he : e ∈ I) : InBall K C e := (weight_mem h he).2

omit [DecidableEq E] in
theorem weight_support {C : Center E → ℂ} (h : weight β K I C ≠ 0) {j : Center E}
    (hj : j.1 ∈ I) : ‖C j‖ ≤ K := by
  obtain ⟨h0,hB⟩ := weight_mem h hj
  rw [← sq_le_sq₀ (norm_nonneg _) h0]
  obtain ⟨e,l⟩ := j
  change ‖C (e,true)‖ ^ 2 + ‖C (e,false)‖ ^ 2 ≤ K ^ 2 at hB
  cases l
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hB
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hB

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
