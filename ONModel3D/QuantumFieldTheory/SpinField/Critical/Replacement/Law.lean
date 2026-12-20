module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Squeeze
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter

/-! Realization of a finite sign update as a probability law.
Continuity in the environment holds even when a height vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

def localLaw (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ⟨∑ b : Assignment Λ, (chance u β σ b).toNNReal • Measure.dirac (assign u σ b), by
    constructor
    rw [sum_apply]
    simp only [smul_apply,measure_univ,← Finset.sum_smul]
    rw [← Real.toNNReal_sum_of_nonneg (fun b _ => (chance_pos u β σ b).le),
      sum_chance,Real.toNNReal_one,one_smul]⟩

theorem integral_localLaw (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hc : Continuous F) :
    (∫ τ, F τ ∂(localLaw u β Λ σ).toMeasure) = update u β Λ F σ := by
  change (∫ τ, F τ ∂(∑ b : Assignment Λ,
    (chance u β σ b).toNNReal • Measure.dirac (assign u σ b))) = _
  rw [integral_finsetSum_measure (fun _ _ => hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_smul_nnreal_measure,integral_dirac,NNReal.smul_def,
    Real.coe_toNNReal _ (chance_pos _ _ _ _).le,smul_eq_mul,mul_comm]

theorem continuous_localLaw (u : Spin N) (β : ℝ) (Λ : Finset Site) :
    Continuous (localLaw u β Λ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [integral_localLaw _ _ _ _ F.continuous]
  exact continuous_update _ _ _ F.continuous

def plusLaw (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :=
  localLaw u β Λ (positive u σ)

theorem integral_plusLaw (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hc : Continuous F) :
    (∫ τ, F τ ∂(plusLaw u β Λ σ).toMeasure) = plus u β Λ F σ :=
  integral_localLaw u β Λ (positive u σ) hc

theorem continuous_plusLaw (u : Spin N) (β : ℝ) (Λ : Finset Site) :
    Continuous (plusLaw u β Λ) :=
  (continuous_localLaw u β Λ).comp (continuous_positive u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
