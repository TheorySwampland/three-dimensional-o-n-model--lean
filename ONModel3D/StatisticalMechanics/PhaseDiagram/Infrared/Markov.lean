module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Source
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! The lazy cubic random walk acts on square-integrable observables by
pullback under translations. Continuous representatives give the same
formula pointwise before passing to the almost-everywhere quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}

def shiftL2 (hi : IsTranslationInvariant μ) (a : Site) :
    Lp ℝ 2 μ.toMeasure →ₗᵢ[ℝ] Lp ℝ 2 μ.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ (shift a) (hi a)

theorem coeFn_shiftL2 (hi : IsTranslationInvariant μ) (a : Site) (f : Lp ℝ 2 μ.toMeasure) :
    shiftL2 hi a f =ᵐ[μ.toMeasure] f ∘ shift a :=
  Lp.coeFn_compMeasurePreserving f (hi a)

theorem shiftL2_zero (hi : IsTranslationInvariant μ) (f : Lp ℝ 2 μ.toMeasure) :
    shiftL2 hi 0 f = f := by
  apply Lp.ext
  have h : shift (N := N) 0 = id := by
    funext σ x
    simp [shift]
  simpa only [h,Function.comp_id] using coeFn_shiftL2 hi 0 f

theorem shiftL2_add (hi : IsTranslationInvariant μ) (a b : Site) (f : Lp ℝ 2 μ.toMeasure) :
    shiftL2 hi (a+b) f = shiftL2 hi a (shiftL2 hi b f) := by
  have h : shift (N := N) (a+b) = shift b ∘ shift a := by
    funext σ x
    simp only [Function.comp_apply,shift,add_assoc]
  apply Lp.ext
  refine (coeFn_shiftL2 hi (a+b) f).trans ?_
  rw [h,← Function.comp_assoc]
  exact ((hi a).quasiMeasurePreserving.ae_eq_comp (coeFn_shiftL2 hi b f)).symm.trans
    (coeFn_shiftL2 hi a _).symm

def markov (hi : IsTranslationInvariant μ) :
    Lp ℝ 2 μ.toMeasure →L[ℝ] Lp ℝ 2 μ.toMeasure :=
  (1/2 : ℝ) • ContinuousLinearMap.id ℝ _ + (1/12 : ℝ) •
    ∑ i : Fin 3, ((shiftL2 hi (step i)).toContinuousLinearMap +
      (shiftL2 hi (-step i)).toContinuousLinearMap)

theorem markov_apply (hi : IsTranslationInvariant μ) (f : Lp ℝ 2 μ.toMeasure) :
    markov hi f = (1/2 : ℝ) • f + (1/12 : ℝ) •
      ∑ i : Fin 3, (shiftL2 hi (step i) f + shiftL2 hi (-step i) f) := by
  simp only [markov,add_apply,smul_apply,ContinuousLinearMap.id_apply,sum_apply]
  rfl

theorem shiftL2_toLp (hi : IsTranslationInvariant μ) (a : Site) (F : C(SpinConfiguration N, ℝ)) :
    shiftL2 hi a (ContinuousMap.toLp 2 μ.toMeasure ℝ F) =
      ContinuousMap.toLp 2 μ.toMeasure ℝ (F.comp ⟨shift a,continuous_shift a⟩) := by
  apply Lp.ext
  exact (coeFn_shiftL2 hi a _).trans
    (((hi a).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ.toMeasure F)).trans
        (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ.toMeasure
          (F.comp ⟨shift a,continuous_shift a⟩)).symm)

theorem markov_toLp (hi : IsTranslationInvariant μ) (F G : C(SpinConfiguration N, ℝ))
    (h : ∀ σ, G σ = (1/2 : ℝ) * F σ + (1/12 : ℝ) *
      ∑ i : Fin 3, (F (shift (step i) σ) + F (shift (-step i) σ))) :
    markov hi (ContinuousMap.toLp 2 μ.toMeasure ℝ F) = ContinuousMap.toLp 2 μ.toMeasure ℝ G := by
  have hg : G = (1/2 : ℝ) • F + (1/12 : ℝ) •
      ∑ i : Fin 3, (F.comp ⟨shift (step i),continuous_shift _⟩ +
        F.comp ⟨shift (-step i),continuous_shift _⟩) := by
    ext σ
    simpa only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
      ContinuousMap.comp_apply,ContinuousMap.coe_mk,smul_eq_mul] using h σ
  simp only [hg,markov_apply,map_add,map_smul,map_sum,shiftL2_toLp]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
