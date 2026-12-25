module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Pendant

/-! The one-site bound of a visit in the mean over the past, moderate.md, section 四. The
read set depends on the configuration, but only through the readings at its own sites, so
the levels of the read set are treated one by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Record (fresh Levels)

section Level

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N} (hab : a ≠ b)
  {R : (I → Spin N) → Finset I}

/-- A bound for every past is a bound for the mean. -/
theorem integral_level_bound (hR : Adapted a b R) (hl : Levels R) {Φ Ψ : (I → Spin N) → ℝ}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) {M : ℝ} (hM : ∀ σ, |Φ σ| ≤ M) (hM' : ∀ σ, |Ψ σ| ≤ M)
    (hb : ∀ σ, |∫ q, Φ (graft hab (R σ) σ q.1 q.2) ∂fresh I N| ≤
      ∫ q, Ψ (graft hab (R σ) σ q.1 q.2) ∂fresh I N) :
    |∫ σ, Φ σ ∂prior I N| ≤ ∫ σ, Ψ σ ∂prior I N := by
  have hs {F : (I → Spin N) → ℝ} (hF : Measurable F) (hK : ∀ σ, |F σ| ≤ M) :
      ∫ σ, F σ ∂prior I N = ∑ S, ∫ σ, Record.level R S σ * F σ ∂prior I N := by
    rw [← integral_finsetSum (f := fun S σ => Record.level R S σ * F σ) _ fun S _ =>
      Integrable.of_bound ((Record.measurable_level hl S).mul hF).aestronglyMeasurable M
        (ae_of_all _ (Record.abs_level_mul_le hK))]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    exact Record.level_sum (R := R) (fun _ => F) σ
  have hg {F : (I → Spin N) → ℝ} (hF : Measurable F) (hK : ∀ σ, |F σ| ≤ M) (S : Finset I) :
      ∫ σ, Record.level R S σ * F σ ∂prior I N =
        ∫ σ, Record.level R S σ * ∫ q, F (graft hab S σ q.1 q.2) ∂fresh I N ∂prior I N := by
    rw [Record.integral_graft hab S (Φ := fun σ => Record.level R S σ * F σ)
      ((Record.measurable_level hl S).mul hF) (Record.abs_level_mul_le hK)]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [(Record.known_level hR S).graft hab, integral_const_mul]
  have hi {F : (I → Spin N) → ℝ} (hF : Measurable F) (hK : ∀ σ, |F σ| ≤ M) (S : Finset I) :
      Integrable (fun σ => Record.level R S σ * ∫ q, F (graft hab S σ q.1 q.2) ∂fresh I N)
        (prior I N) := by
    have h1 : Integrable (fun p : (I → Spin N) × (I → Spin N) × (I → Circle) =>
        F (graft hab S p.1 p.2.1 p.2.2)) ((prior I N).prod (fresh I N)) :=
      Integrable.of_bound (hF.comp (Record.continuous_graft hab S).measurable).aestronglyMeasurable
        M (ae_of_all _ fun p => hK _)
    refine h1.integral_prod_left.bdd_mul (c := 1)
      (Record.measurable_level hl S).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    exact Record.abs_level_le σ
  rw [hs hΦ hM, hs hΨ hM']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [hg hΦ hM, hg hΨ hM']
  refine (Real.norm_eq_abs _).symm.trans_le
    (norm_integral_le_of_norm_le (hi hΨ hM' S) (ae_of_all _ fun σ => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Record.level_nonneg σ)]
  by_cases h : R σ = S
  · subst h
    exact mul_le_mul_of_nonneg_left (hb σ) (Record.level_nonneg σ)
  · rw [Record.level, ite_eq_right h, zero_mul, zero_mul]

end Level

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
