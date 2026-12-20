module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Decompose
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Family
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing limits of bounded continuous readings through the ergodic
decomposition in continuity/quenched.md, lines 80–95. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β B c : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
  [CompactSpace (Length.Family N β)] {F : ℕ → SpinConfiguration N → ℝ}

private theorem limit_integral_mixture [MeasurableSpace (Length.Family N β)]
    [BorelSpace (Length.Family N β)] (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hF : ∀ a, Continuous (F a)) (hB : ∀ a σ, |F a σ| ≤ B)
    (Z : Length.Family N β → ℝ)
    (he : ∀ ν : Length.Family N β,
      Tendsto (fun a => ∫ σ, F a σ ∂ν.val.toMeasure) atTop (𝓝 (Z ν))) :
    ∃ π : ProbabilityMeasure (Length.Family N β), Integrable Z π.toMeasure ∧
      Tendsto (fun a => ∫ σ, F a σ ∂μ.toMeasure) atTop (𝓝 (∫ ν, Z ν ∂π.toMeasure)) := by
  obtain ⟨π,hπ⟩ := exists_ergodic_mixture (fun ν : Length.Family N β => ν.val)
    continuous_subtypeVal (fun ν hν => ⟨⟨ν,hν⟩,rfl⟩) ht hg
  let R (a : ℕ) (ν : Length.Family N β) := ∫ σ, F a σ ∂ν.val.toMeasure
  have hm (a) : AEStronglyMeasurable (R a) π.toMeasure :=
    ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨F a,hF a⟩ : C(SpinConfiguration N,ℝ))).comp continuous_subtypeVal).aestronglyMeasurable
  have hb (a ν) : ‖R a ν‖ ≤ B := by
    exact (norm_integral_le_of_norm_le_const (μ := ν.val.toMeasure) (f := F a)
      (ae_of_all _ fun σ => (Real.norm_eq_abs _).trans_le (hB a σ))).trans_eq
        (by rw [probReal_univ, mul_one])
  have hl : ∀ᵐ ν ∂π.toMeasure, Tendsto (fun a => R a ν) atTop (𝓝 (Z ν)) := ae_of_all _ he
  refine ⟨π, (integrable_const B).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_, ?_⟩
  · exact ae_of_all _ fun ν => le_of_tendsto (he ν).norm (Eventually.of_forall fun a => hb a ν)
  · exact (tendsto_integral_of_dominated_convergence (fun _ => B) hm (integrable_const _)
      (fun a => ae_of_all _ (hb a)) hl).congr fun a => (hπ ⟨F a,hF a⟩).symm

theorem exists_limit_le_of_ergodic (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hF : ∀ a, Continuous (F a)) (hB : ∀ a σ, |F a σ| ≤ B)
    (he : ∀ ν : Length.Family N β, ∃ z : ℝ, z ≤ c ∧
      Tendsto (fun a => ∫ σ, F a σ ∂ν.val.toMeasure) atTop (𝓝 z)) :
    ∃ z : ℝ, z ≤ c ∧ Tendsto (fun a => ∫ σ, F a σ ∂μ.toMeasure) atTop (𝓝 z) := by
  let : MeasurableSpace (Length.Family N β) := borel _
  let : BorelSpace (Length.Family N β) := ⟨rfl⟩
  choose Z hZ hl using he
  obtain ⟨π,hi,hπ⟩ := limit_integral_mixture ht hg hF hB Z hl
  refine ⟨_, ?_, hπ⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi (integrable_const c) hZ

theorem tendsto_zero_of_ergodic (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hF : ∀ a, Continuous (F a)) (hB : ∀ a σ, |F a σ| ≤ B)
    (he : ∀ ν : Length.Family N β,
      Tendsto (fun a => ∫ σ, F a σ ∂ν.val.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun a => ∫ σ, F a σ ∂μ.toMeasure) atTop (𝓝 0) := by
  let : MeasurableSpace (Length.Family N β) := borel _
  let : BorelSpace (Length.Family N β) := ⟨rfl⟩
  obtain ⟨π,_,hπ⟩ := limit_integral_mixture ht hg hF hB (fun _ => 0) he
  simpa only [integral_zero] using hπ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
