module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A power tail of order q gives moments of every order below q. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory Set

/-- Moments from a power tail. -/
theorem lintegral_rpow_le_of_tail {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} (h0 : ∀ ω, 0 ≤ f ω) (hf : Measurable f) {C p q : ℝ}
    (hC : 0 ≤ C) (hp : 0 < p) (hq : p < q)
    (h : ∀ s : ℝ, 2 ≤ s → μ.real {ω | s < f ω} ≤ C * s ^ (-q)) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ ≤
      ENNReal.ofReal (p * (2 ^ p / p + C * (2 ^ (p - q) / (q - p)))) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ h0) hf.aemeasurable hp,
    ENNReal.ofReal_mul hp.le]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have h2 : (0:ℝ) ≤ 2 := zero_le_two
  rw [← Ioc_union_Ioi_eq_Ioi h2, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    ENNReal.ofReal_add (by positivity)
      (mul_nonneg hC (div_nonneg (by positivity) (sub_nonneg.mpr hq.le)))]
  refine add_le_add ?_ ?_
  · have hi : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioc 0 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith only [hp]))
    have he : ∫ t in Ioc (0:ℝ) 2, t ^ (p - 1) = 2 ^ p / p := by
      rw [← intervalIntegral.integral_of_le h2, integral_rpow (.inl (by linarith only [hp])),
        sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
    rw [← he, ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => Real.rpow_nonneg ht.1.le _))]
    exact lintegral_mono fun t => mul_le_of_le_one_left zero_le prob_le_one
  · have ha : p - q - 1 < -1 := by linarith only [hq]
    have hi : IntegrableOn (fun t : ℝ => C * t ^ (p - q - 1)) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt ha zero_lt_two).const_mul C
    have he : ∫ t in Ioi (2:ℝ), C * t ^ (p - q - 1) = C * (2 ^ (p - q) / (q - p)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt ha zero_lt_two, sub_add_cancel,
        neg_div, ← div_neg, neg_sub]
    rw [← he, ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht =>
        mul_nonneg hC (Real.rpow_nonneg (h2.trans (mem_Ioi.mp ht).le) _)))]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht' : (2:ℝ) < t := ht
    have ht0 : 0 < t := by linarith only [ht']
    have h3 : μ {ω | t < f ω} ≤ ENNReal.ofReal (C * t ^ (-q)) := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (h t ht'.le)
    refine (mul_le_mul_of_nonneg_right h3 zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg ht0.le _)), mul_assoc,
      ← Real.rpow_add ht0]
    exact congrArg (fun r : ℝ => ENNReal.ofReal (C * t ^ r)) (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
