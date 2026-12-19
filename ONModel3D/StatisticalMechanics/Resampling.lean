module

public import ONModel3D.StatisticalMechanics.FiniteVolume
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuity of the resampling operation and centering at fixed exterior spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Λ : Finset Site}

private theorem continuous_integral_reference {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] {f : X → Pattern N Λ → ℝ}
    (hf : Continuous f.uncurry) :
    Continuous fun x => ∫ η, f x η ∂reference N Λ := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := reference N Λ) hf isCompact_univ

/-- Continuous tests may depend jointly on the parameters and the sampled pattern. -/
theorem continuous_finiteExpectation {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X]
    {t : X → ℝ} {b : X → Site → SpinSpace N} {f : X → Pattern N Λ → ℝ}
    (ht : Continuous t) (hb : Continuous b) (hf : Continuous f.uncurry) :
    Continuous fun x => finiteExpectation (t x) Λ (b x) (f x) := by
  have hw : Continuous (Function.uncurry fun x => weight (t x) Λ (b x)) :=
    continuous_weight_param (ht.comp continuous_fst) (hb.comp continuous_fst) continuous_snd
  exact (continuous_integral_reference (f := fun x η => f x η * weight (t x) Λ (b x) η)
    (hf.mul hw)).div (continuous_integral_reference hw) fun x => (partition_pos _ _ _).ne'

/-- Average a test after replacing the spins in `Λ`. The test can read any exterior spins. -/
def resample (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) : ℝ :=
  finiteExpectation β Λ (fun x => (σ x).val) fun η => F (fillRegion Λ σ η)

theorem continuous_resample_joint (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ)) :
    Continuous fun p : ℝ × SpinConfiguration N => resample p.1 Λ F p.2 := by
  apply continuous_finiteExpectation (t := Prod.fst)
    (b := fun p : ℝ × SpinConfiguration N => fun x => (p.2 x).val)
    (f := fun p η => F (fillRegion Λ p.2 η)) continuous_fst
  · exact continuous_pi fun x =>
      continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd)
  · exact F.continuous.comp ((continuous_fillRegion Λ).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem continuous_resample (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ)) :
    Continuous (resample β Λ F) :=
  (continuous_resample_joint Λ F).comp (continuous_const.prodMk continuous_id)

theorem fill_twice (Λ : Finset Site) (σ : SpinConfiguration N) (η ξ : Pattern N Λ) :
    fillRegion Λ (fillRegion Λ σ η) ξ = fillRegion Λ σ ξ := by
  funext x
  by_cases h : x ∈ Λ <;> simp [fillRegion, h]

theorem field_fill (Λ : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) (x : Site) :
    field Λ (fun y => (σ y).val) η x = (fillRegion Λ σ η x).val := by
  by_cases h : x ∈ Λ <;> simp [field, fillRegion, h]

theorem weight_fill (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    weight β Λ (fun y => (σ y).val) η =
      Real.exp (β * ∑ e ∈ incidentBonds Λ,
        ⟪(fillRegion Λ σ η e.1).val, (fillRegion Λ σ η (e.1 + Pi.single e.2 1)).val⟫_ℝ) := by
  simp only [← field_fill]
  rfl

theorem resample_fill (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) (η : Pattern N Λ) :
    resample β Λ F (fillRegion Λ σ η) = resample β Λ F σ := by
  simp only [resample, finiteExpectation, weight_fill, fill_twice]

/-- The unnormalized integral of the centered test over the replaced spins vanishes. -/
theorem integral_centered (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) :
    (∫ η, (F (fillRegion Λ σ η) - resample β Λ F (fillRegion Λ σ η)) *
      weight β Λ (fun x => (σ x).val) η ∂reference N Λ) = 0 := by
  let b := fun x => (σ x).val
  have hf : Integrable (fun η => F (fillRegion Λ σ η) * weight β Λ b η) (reference N Λ) :=
    ((F.continuous.comp (continuous_fill Λ σ)).mul
      (continuous_weight β Λ b)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [resample_fill, sub_mul]
  rw [integral_sub hf ((integrable_weight β Λ b).const_mul _), integral_const_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (partition_pos β Λ b).ne').symm

/-- The DLR condition in terms of continuous observations and the resampling operator. -/
theorem isGibbsState_iff (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    IsGibbsState β ν ↔ ∀ (Λ S : Finset Site) (F : C(Pattern N S, ℝ)),
      (∫ σ, observe F σ ∂ν.toMeasure) = ∫ σ, resample β Λ (observe F) σ ∂ν.toMeasure :=
  Iff.rfl

theorem isClosed_gibbs (N : ℕ+) (β : ℝ) :
    IsClosed {ν : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β ν} := by
  simp only [isGibbsState_iff, Set.ofPred_forall]
  refine isClosed_iInter fun Λ => isClosed_iInter fun S => isClosed_iInter fun F => ?_
  exact isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap (observe F))
    (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, continuous_resample β Λ (observe F)⟩ : C(SpinConfiguration N, ℝ)))

theorem isCompact_gibbs (N : ℕ+) (β : ℝ) :
    IsCompact {ν : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β ν} :=
  (isClosed_gibbs N β).isCompact

end QFTModel.ONModel3D.StatisticalMechanics
end
