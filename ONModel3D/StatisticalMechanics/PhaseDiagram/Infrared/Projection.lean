module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.MarkovLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Pairing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Heat
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Adjointness of the two lazy averages, on the source and on the
spin observable. In an ergodic state the missing low-frequency
observable converges to its ordinary mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

def observable (f : Source N) : C(SpinConfiguration N,ℝ) := ⟨couple f,continuous_couple f⟩

def centered (μ : ProbabilityMeasure (SpinConfiguration N)) (f : Source N)
    (σ : SpinConfiguration N) : ℝ := couple f σ - ∫ τ, couple f τ ∂μ.toMeasure

theorem continuous_centered (μ : ProbabilityMeasure (SpinConfiguration N)) (f : Source N) :
    Continuous (centered μ f) :=
  (continuous_couple f).sub continuous_const

theorem markov_observable (ht : IsTranslationInvariant μ) (f : Source N) :
    markov ht (ContinuousMap.toLp 2 μ.toMeasure ℝ (observable f)) =
      ContinuousMap.toLp 2 μ.toMeasure ℝ (observable (heat f)) := by
  apply markov_toLp
  intro σ
  simp only [observable,ContinuousMap.coe_mk,heat_shift,couple_add,couple_smul,couple_sum,
    couple_relocate,one_div]

theorem markov_pow_observable (ht : IsTranslationInvariant μ) (n : ℕ) (f : Source N) :
    (markov ht ^ n) (ContinuousMap.toLp 2 μ.toMeasure ℝ (observable f)) =
      ContinuousMap.toLp 2 μ.toMeasure ℝ (observable ((heat ^ n) f)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' heat,mul_apply_eq_comp,mul_apply_eq_comp,ih,markov_observable]

theorem tendsto_observable_heat (he : IsErgodicGibbsState β μ) (f : Source N) :
    Tendsto (fun n : ℕ => ContinuousMap.toLp 2 μ.toMeasure ℝ (observable ((heat ^ n) f)))
      atTop (𝓝 (ContinuousMap.toLp 2 μ.toMeasure ℝ
        (ContinuousMap.const _ (∫ σ, couple f σ ∂μ.toMeasure)))) := by
  have h := tendsto_markov_pow he (observable f)
  simp_rw [markov_pow_observable] at h
  exact h

theorem exists_centered_subseq (he : IsErgodicGibbsState β μ) (f : Source N) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ σ ∂μ.toMeasure,
      Tendsto (fun n => couple (laplace (potential (u n) f)) σ) atTop (𝓝 (centered μ f σ)) := by
  obtain ⟨u,hu,hl⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_observable_heat he f)).exists_seq_tendsto_ae
  refine ⟨u,hu,?_⟩
  have ha (n : ℕ) : ContinuousMap.toLp 2 μ.toMeasure ℝ (observable ((heat ^ (u n)) f))
      =ᵐ[μ.toMeasure] couple ((heat ^ (u n)) f) := ContinuousMap.coeFn_toLp _ _
  have hb := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ.toMeasure
    (ContinuousMap.const (SpinConfiguration N) (∫ σ, couple f σ ∂μ.toMeasure))
  filter_upwards [hl,ae_all_iff.mpr ha,hb] with σ hσ hea heb
  rw [heb,ContinuousMap.const_apply] at hσ
  simp only [laplace_potential,couple_sub,centered]
  exact tendsto_const_nhds.sub (hσ.congr' (Eventually.of_forall hea))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
