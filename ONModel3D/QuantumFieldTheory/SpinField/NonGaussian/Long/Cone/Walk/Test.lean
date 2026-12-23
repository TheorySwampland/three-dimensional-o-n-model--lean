module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Result
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-! Test the position of the first mark against a bounded function with a linear modulus at the origin. The tails at all radii are integrated with one power of the radius, which leaves the same square root of the scales and no logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {U : Space → ℝ≥0∞} {W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞}
  {v : Space → ℝ≥0} {e : Space} {t r B ξ C K : ℝ} {H : Space → ℝ}

/-- The position of the first mark of a path from the origin. -/
def first (W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞) (v : Space → ℝ≥0) : Measure Space :=
  volume.withDensity fun y => W v 0 y * v y

theorem Field.density (h : Field U W) (hv : Admissible v) :
    Measurable fun y => W v 0 y * (v y : ℝ≥0∞) :=
  (h.start hv 0).mul hv.1.coe_nnreal_ennreal

theorem Field.first_le (h : Field U W) (hv : Admissible v) : first W v univ ≤ 1 := by
  rw [first,withDensity_apply _ .univ,Measure.restrict_univ]
  exact h.total v hv 0

theorem Field.first_tail (h : Field U W) (hv : Admissible v) (t : ℝ) :
    first W v {y | t ≤ ‖y‖} ≤ avoid W v t 0 := by
  have hs : {y : Space | t ≤ ‖y‖} = (ball 0 t)ᶜ := by
    ext y
    simp only [mem_ofPred_eq,mem_compl_iff,mem_ball_zero_iff,not_lt]
  have hb : first W v (ball 0 t) = ∫⁻ y in ball 0 t, W v 0 y * v y :=
    withDensity_apply _ measurableSet_ball
  rw [avoid,← hb,hs]
  have hf : first W v (ball 0 t) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans (h.first_le hv))
  refine ENNReal.le_sub_of_add_le_right hf ?_
  rw [add_comm,measure_add_measure_compl measurableSet_ball]
  exact h.first_le hv

theorem power_integral (hξ : 0 < ξ) (hK : 0 ≤ K) :
    (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (K * t^(ξ-1))) = ENNReal.ofReal (K/ξ) := by
  have hr : -1 < ξ-1 := by linarith only [hξ]
  have hi := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).1).const_mul K
  have hn : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ K * t^(ξ-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hK (Real.rpow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (.inl hr),sub_add_cancel,
    Real.one_rpow,Real.zero_rpow hξ.ne',sub_zero,mul_one_div]

/-- The mean of the truncated radius of the first mark. -/
theorem Field.radius (h : Field U W) (hv : Admissible v) (hξ : 0 < ξ) (hC : 0 ≤ C) (hr : 0 < r)
    (ht : ∀ t, r ≤ t → t ≤ 1 →
      avoid W v t 0 ≤ ENNReal.ofReal (C * (r/t)^(-ξ) * √(size U r / size U t))) :
    (∫⁻ y, ENNReal.ofReal (min ‖y‖ 1) ∂first W v) ≤
      ENNReal.ofReal (r + C * r^(-ξ) * √(size U r / size U 1) / ξ) := by
  have hU := h.base
  have hm : Measurable fun y : Space => min ‖y‖ 1 := measurable_norm.min measurable_const
  rw [lintegral_eq_lintegral_meas_le _ (ae_of_all _ fun y => le_min (norm_nonneg y) zero_le_one)
    hm.aemeasurable]
  let L := C * r^(-ξ) * √(size U r / size U 1)
  have hL : 0 ≤ L := by positivity
  have hpoint (t : ℝ) (hp : 0 < t) : first W v {y | t ≤ min ‖y‖ 1} ≤
      (Ioc 0 r).indicator (fun _ => 1) t +
        (Ioc 0 1).indicator (fun t => ENNReal.ofReal (L * t^(ξ-1))) t := by
    rcases le_or_gt t 1 with h1 | h1
    · rcases le_or_gt t r with h2 | h2
      · rw [indicator_of_mem (show t ∈ Ioc 0 r from ⟨hp,h2⟩)]
        exact ((measure_mono (subset_univ _)).trans (h.first_le hv)).trans le_self_add
      · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨hp,h1⟩)]
        refine le_trans ?_ le_add_self
        have hs : {y : Space | t ≤ min ‖y‖ 1} ⊆ {y | t ≤ ‖y‖} := by
          intro y hy
          exact (show t ≤ min ‖y‖ 1 from hy).trans (min_le_left _ _)
        refine (measure_mono hs).trans ((h.first_tail hv t).trans ((ht t h2.le h1).trans
          (ENNReal.ofReal_le_ofReal ?_)))
        have hp1 : 0 < size U 1 := hU.scale.pos one_pos
        have hpt : 0 < size U t := hU.scale.pos hp
        have hq : √(size U r / size U t) ≤ √(size U r / size U 1) * t⁻¹ := by
          have hq0 : 0 ≤ size U r / size U 1 := div_nonneg ENNReal.toReal_nonneg hp1.le
          rw [← Real.sqrt_sq (inv_pos.mpr hp).le,← Real.sqrt_mul hq0]
          refine Real.sqrt_le_sqrt ?_
          have hl := hU.scale.lower hp h1
          change (t/1)^2 * size U 1 ≤ size U t at hl
          rw [div_one] at hl
          rw [inv_pow,← div_eq_mul_inv,div_div]
          exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by positivity)
            (by rw [mul_comm]; exact hl)
        have he : (r/t)^(-ξ) = r^(-ξ) * t^ξ := by
          rw [Real.div_rpow hr.le hp.le,Real.rpow_neg hp.le,div_inv_eq_mul]
        rw [he,Real.rpow_sub_one hp.ne']
        refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_
        unfold L
        ring
    · have hs : {y : Space | t ≤ min ‖y‖ 1} = ∅ := eq_empty_of_forall_notMem fun y hy =>
        not_le.mpr h1 (hy.trans (min_le_right _ _))
      rw [hs,measure_empty]
      exact zero_le
  have hm' : Measurable fun t : ℝ => ENNReal.ofReal (L * t^(ξ-1)) :=
    (measurable_id.pow_const _ |>.const_mul _).ennreal_ofReal
  refine (setLIntegral_mono ((measurable_const.indicator measurableSet_Ioc).add
    (hm'.indicator measurableSet_Ioc)) hpoint).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  have h1 : Measurable ((Ioc (0:ℝ) r).indicator fun _ => (1:ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Ioc
  simp only [Pi.add_apply]
  rw [lintegral_add_left h1,lintegral_indicator_const measurableSet_Ioc,one_mul,Real.volume_Ioc,
    sub_zero,lintegral_indicator measurableSet_Ioc,power_integral hξ hL,
    ← ENNReal.ofReal_add hr.le (div_nonneg hL hξ.le)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
