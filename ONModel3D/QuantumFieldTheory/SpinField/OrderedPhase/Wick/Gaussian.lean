module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.GaussianMoment

/-! On a repeated vector test, all partners of the marked slot give
the same second moment times the complementary moment. This recovers
the scalar Gaussian recurrence, including the zero-variance case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open MeasureTheory ProbabilityTheory

variable {N : ℕ+} {μ : FieldLaw N}

private theorem integral_pow_add_two (h : MomentData μ) (u : SpinTest N) (n : ℕ)
    (hz : h.remainder (0 : Fin (n+2)) (fun _ => u) = 0) :
    (∫ ω, (ω u)^(n+2) ∂μ.toMeasure) =
      (n+1 : ℝ) * (∫ ω, (ω u)^2 ∂μ.toMeasure) * ∫ ω, (ω u)^n ∂μ.toMeasure := by
  have hpair (j : Fin (n+2)) (hj : j ∈ Finset.univ.erase 0) :
      h.splitMoment {0,j} (fun _ => u) =
        (∫ ω, (ω u)^2 ∂μ.toMeasure) * ∫ ω, (ω u)^n ∂μ.toMeasure := by
    have hne : (0 : Fin (n+2)) ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [h.splitMoment_apply,blockMoment,Finset.prod_const,Finset.card_compl,
      Finset.card_pair hne,Fintype.card_fin,Nat.add_sub_cancel]
  rw [h.remainder_apply,sub_eq_zero,Finset.sum_congr rfl hpair,Finset.sum_const,nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
    show n+2-1 = n+1 by omega,Nat.cast_add,Nat.cast_one,← mul_assoc] at hz
  simpa only [mixedMoment,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hz

theorem MomentData.isGaussian_of_remainder_eq_zero (h : MomentData μ)
    (hz : ∀ (n : ℕ) (i : Fin n) (f : Fin n → SpinTest N), h.remainder i f = 0)
    (u : SpinTest N) : IsGaussian (μ.toMeasure.map (fun ω => ω u)) := by
  have hu : AEMeasurable (fun ω : Field N => ω u) μ.toMeasure :=
    (continuous_eval_const u).measurable.aemeasurable
  have : IsProbabilityMeasure (μ.toMeasure.map (fun ω => ω u)) :=
    (Measure.isProbabilityMeasure_map_iff hu).mpr inferInstance
  have hpow (n : ℕ) : (∫ x : ℝ, x^n ∂μ.toMeasure.map (fun ω => ω u)) =
      ∫ ω, (ω u)^n ∂μ.toMeasure :=
    integral_map hu (continuous_id.pow n).aestronglyMeasurable
  apply isGaussian_of_moment_recurrence
  · intro n
    apply (integrable_map_measure (continuous_id.pow n).aestronglyMeasurable hu).mpr
    simpa only [Function.comp_def,Pi.pow_apply,id_eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      using h.integrable n (fun _ => u)
  · refine (integral_map hu continuous_id.aestronglyMeasurable).trans ?_
    have he := hz 1 0 (fun _ => u)
    rw [h.remainder_apply,show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ by decide,
      Finset.sum_empty,sub_zero] at he
    simpa only [mixedMoment,Fin.prod_univ_one,id_eq] using he
  · intro n
    rw [hpow,hpow,hpow]
    exact integral_pow_add_two h u n (hz _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
