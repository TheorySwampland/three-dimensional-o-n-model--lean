module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Relative entropy of a countable box law. Reversing the infinite strands
can give at most two choices for each strand meeting the boundary. The
resulting cost in the log-likelihood is integrable with only a first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open MeasureTheory InformationTheory

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} {f : X → ℝ}

section Finite

variable [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- The reverse density controls the negative part even when the reference
measure is not absolutely continuous with respect to the first measure. -/
theorem klDiv_le_of_llr_le (hac : P ≪ Q) (hf : Integrable f P) (hle : llr P Q ≤ᵐ[P] f) :
    klDiv P Q ≤ ENNReal.ofReal ((∫ x, f x ∂P) + Q.real Set.univ - P.real Set.univ) := by
  have hlo : (fun x => -(Q.rnDeriv P x).toReal) ≤ᵐ[P] llr P Q := by
    filter_upwards [exp_neg_llr hac] with x hx
    exact neg_le.mpr (((lt_add_one _).le.trans (Real.add_one_le_exp _)).trans_eq hx)
  have hi : Integrable (llr P Q) P :=
    integrable_of_le_of_le (stronglyMeasurable_llr P Q).aestronglyMeasurable hlo hle
      Measure.integrable_toReal_rnDeriv.neg hf
  rw [klDiv_of_ac_of_integrable hac hi]
  exact ENNReal.ofReal_le_ofReal
    (sub_le_sub (add_le_add (integral_mono_ae hi hf hle) le_rfl) le_rfl)

variable [Countable X] [MeasurableSingletonClass X]

/-- A variable exponential envelope on atoms suffices. No lower bound on
the positive atom masses and no bound on the cardinality are needed. -/
theorem klDiv_le_of_singleton_le (hf : Integrable f P)
    (h : ∀ x, P.real {x} ≤ Real.exp (f x) * Q.real {x}) :
    klDiv P Q ≤ ENNReal.ofReal ((∫ x, f x ∂P) + Q.real Set.univ - P.real Set.univ) := by
  have hac : P ≪ Q := by
    intro s hs
    apply (measure_null_iff_singleton (Set.to_countable s)).mpr
    intro x hx
    have hq := (measure_null_iff_singleton (Set.to_countable s)).mp hs x hx
    have hp := h x
    rw [(measureReal_eq_zero_iff (measure_ne_top Q {x})).mpr hq,mul_zero] at hp
    exact (measureReal_eq_zero_iff (measure_ne_top P {x})).mp
      (le_antisymm hp measureReal_nonneg)
  apply klDiv_le_of_llr_le hac hf
  have hq : ∀ᵐ x ∂P, 0 < Q.real {x} := by
    refine ae_iff_of_countable.mpr fun x hx => ?_
    exact ENNReal.toReal_pos (fun he => hx (hac he)) (measure_ne_top Q {x})
  filter_upwards [exp_llr_of_ac P Q hac,hq] with x hx hpos
  apply Real.exp_le_exp.mp
  change Real.exp (llr P Q x) = (P.rnDeriv Q x).toReal at hx
  rw [hx]
  apply le_of_mul_le_mul_right _ hpos
  have he := Measure.setIntegral_toReal_rnDeriv hac {x}
  rw [integral_singleton,smul_eq_mul,mul_comm] at he
  exact he.trans_le (h x)

end Finite

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  [Countable X] [MeasurableSingletonClass X]

/-- The additive boundary cost and the binary choices in the box
comparison give the two terms in the entropy estimate. -/
theorem klDiv_le_boundary {C : ℝ} {b : X → ℕ} (hb : Integrable (fun x => (b x : ℝ)) P)
    (h : ∀ x, P.real {x} ≤ Real.exp C * 2 ^ b x * Q.real {x}) :
    klDiv P Q ≤ ENNReal.ofReal (C + (∫ x, (b x : ℝ) ∂P) * Real.log 2) := by
  have hi := hb.mul_const (Real.log 2)
  have he := klDiv_le_of_singleton_le (Q := Q) ((integrable_const C).add hi) (by
    intro x
    change P.real {x} ≤ Real.exp (C + (b x : ℝ) * Real.log 2) * Q.real {x}
    rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_log zero_lt_two]
    exact h x)
  rw [integral_add' (integrable_const C) hi,integral_const,probReal_univ,smul_eq_mul,
    one_mul,integral_mul_const,probReal_univ,add_sub_cancel_right] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
