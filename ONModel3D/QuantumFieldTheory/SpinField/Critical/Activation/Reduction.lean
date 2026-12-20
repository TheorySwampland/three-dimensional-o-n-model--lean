module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Ward

/-! Zero-magnetization projection reduction of
os/vector/activate.md and continuity/resample.md. The only finite
inputs left here are the two inequalities on weighted disc factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {β : ℝ} {μ ν μ' ν' : ProbabilityMeasure (SpinConfiguration N)}
  {C D : ℝ≥0}

def FinitePairs (β : ℝ) (i j : Fin N) : Prop :=
  ∀ {T : Type} [AddCommGroup T] [Fintype T] (q : Site →+ T),
    PositivePairs β q i j ∧ CovarianceBound β q i j

theorem FinitePairs.pressure (hf : FinitePairs β i j) (e : Residual i j) (k : ℕ) :
    HasPressure β e k := by
  refine ⟨activityRadius (large k) (removalRate k) k,
    pressureRate (large k) (insertionRate k) k,
    activityRadius_pos (large_pos k).le (removalRate_nonneg k) k,
    pressureRate_nonneg (large_pos k).le (insertionRate_nonneg k) k,?_⟩
  intro T _ _ q A p b hi h δ hh _ hd hδ
  obtain ⟨hp,hc⟩ := hf q
  exact translated_pressure β q e h p b A hi hp hc
    ((translated q p b).ward e hp A h) hh hd hδ

theorem FinitePairs.stable (hf : FinitePairs β i j) (hN : 3 ≤ N.val)
    (hm : spontaneousMagnetization N β = 0)
    (k : ℕ) (p : Fin k → Slot i j) (b : Fin k → Bool) : Stable β (window p b) := by
  obtain ⟨e⟩ := exists_residual hN i j
  exact (hf.pressure e k).stable hm p b

theorem FinitePairs.map_pr_eq (hf : FinitePairs β i j) (hN : 3 ≤ N.val)
    (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (ht' : IsTranslationInvariant ν) (hg' : IsGibbsState β ν)
    (hμ : IsGibbsState β μ') (hν : IsGibbsState β ν')
    (hc : μ'.toMeasure ≤ C • μ.toMeasure) (hd : ν'.toMeasure ≤ D • ν.toMeasure) :
    μ'.toMeasure.map (pr i j) = ν'.toMeasure.map (pr i j) := by
  obtain ⟨e⟩ := exists_residual hN i j
  exact map_pr_eq_of_pressure (hf.pressure e) hm ht hg ht' hg' hμ hν hc hd

theorem FinitePairs.stationary (hf : FinitePairs β i j) (hN : 3 ≤ N.val)
    (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (ht' : IsTranslationInvariant ν) (hg' : IsGibbsState β ν) :
    μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j) :=
  hf.map_pr_eq hN hm ht hg ht' hg' hg hg' (C := 1) (D := 1)
    (one_smul _ _).ge (one_smul _ _).ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
