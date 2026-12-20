module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SampleSource
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.InfraredControl

/-! A common subgaussian estimate for the centered field at every real
scale at least one. The estimate uses the centered Green-form bound and
all vector Schwartz tests, with the same continuous seminorm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Infrared

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {R : Scale}

theorem continuous_fluctuation_eval (v : SpinSpace N) (R : Scale) (f : SpinTest N) :
    Continuous (fun σ => fluctuation v R σ f) :=
  (continuous_eval_const f).comp (continuous_fluctuation v R)

theorem exists_fluctuation_exponential_bound_of_infrared :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {v : SpinSpace N} {R : Scale}, InfraredControl β ν → 0 < β → magnetization ν = v →
      1 ≤ R.val → ∀ (f : SpinTest N) (t : ℝ),
        (∫ σ, Real.exp (t * fluctuation v R σ f) ∂ν.toMeasure) ≤
          Real.exp (t^2 * (C / β * (sampleSeminorm N f)^2) / 2) := by
  obtain ⟨C,hC,H⟩ := exists_scaledSource_bound
  refine ⟨C,hC,?_⟩
  intro N β ν v R he hβ hv hR f t
  refine exponential_bound_of_limit (l := atTop)
    (A := fun S σ => t * centered ν (scaledSource R f S) σ)
    (fun _ => continuous_const.mul (continuous_centered _ _))
    (continuous_const.mul (continuous_fluctuation_eval _ _ _))
    (ae_of_all _ fun σ => (tendsto_centered_scaledSource he.stationary hv R f σ).const_mul t) ?_
  intro S
  refine (he.bound _ t).trans (Real.exp_le_exp.mpr ?_)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by norm_num)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (H N R hR f S) hβ.le

theorem exists_fluctuation_even_bound_of_infrared (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {v : SpinSpace N} {R : Scale}, InfraredControl β ν → magnetization ν = v →
      1 ≤ R.val → ∀ (f : SpinTest N) (m : ℕ),
        (∫ σ, (fluctuation v R σ f)^(2*m) ∂ν.toMeasure) ≤
          ((2*m).factorial : ℝ) * Real.exp (1/2) * C^m * (sampleSeminorm N f)^(2*m) := by
  obtain ⟨C,hC,H⟩ := exists_fluctuation_exponential_bound_of_infrared
  refine ⟨C / β,by positivity,?_⟩
  intro N ν v R he hv hR f m
  have h := even_moment_of_exponential_bound (continuous_fluctuation_eval v R f)
    (mul_nonneg (div_nonneg hC.le hβ.le) (sq_nonneg _)) (H he hβ hv hR f) m
  rwa [mul_pow,← pow_mul,← mul_assoc] at h

theorem exists_fluctuation_exponential_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {v : SpinSpace N} {R : Scale}, IsErgodicGibbsState β ν → 0 < β → magnetization ν = v →
      1 ≤ R.val → ∀ (f : SpinTest N) (t : ℝ),
        (∫ σ, Real.exp (t * fluctuation v R σ f) ∂ν.toMeasure) ≤
          Real.exp (t^2 * (C / β * (sampleSeminorm N f)^2) / 2) := by
  obtain ⟨C,hC,H⟩ := exists_fluctuation_exponential_bound_of_infrared
  exact ⟨C,hC,fun he hβ => H (InfraredControl.of_ergodic he hβ) hβ⟩

theorem exists_fluctuation_even_bound (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {v : SpinSpace N} {R : Scale}, IsErgodicGibbsState β ν → magnetization ν = v →
      1 ≤ R.val → ∀ (f : SpinTest N) (m : ℕ),
        (∫ σ, (fluctuation v R σ f)^(2*m) ∂ν.toMeasure) ≤
          ((2*m).factorial : ℝ) * Real.exp (1/2) * C^m * (sampleSeminorm N f)^(2*m) := by
  obtain ⟨C,hC,H⟩ := exists_fluctuation_even_bound_of_infrared hβ
  exact ⟨C,hC,fun he => H (InfraredControl.of_ergodic he hβ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
