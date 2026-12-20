module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Subsequence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.Basic

/-! A mixed moment shared by all subsequential field limits is the limit
of that moment along all positive real scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem tendsto_mixedMoment_of_common (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    {n : ℕ} (f : Fin n → SpinTest N) (c : ℝ)
    (hc : ∀ {R : ℕ → Scale} {μ : FieldLaw N}, Tendsto R atTop atTop →
      HasFieldLimit atTop (fun j => ν.map (fluctuation (magnetization ν) (R j))) μ →
        mixedMoment μ f = c) :
    Tendsto (fun r : Scale => mixedMoment (ν.map (fluctuation (magnetization ν) r)) f)
      atTop (𝓝 c) := by
  apply tendsto_of_subseq_tendsto
  intro R hR
  obtain ⟨k,μ,hk,hμ⟩ := exists_fluctuation_limit_subseq he hβ rfl hR
  refine ⟨k,?_⟩
  rw [← hc (hR.comp hk.tendsto_atTop) hμ]
  exact (hμ.2 n f).2.2

theorem tendsto_pair_of_common (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (f g : SpinTest N) (c : ℝ)
    (hc : ∀ {R : ℕ → Scale} {μ : FieldLaw N}, Tendsto R atTop atTop →
      HasFieldLimit atTop (fun j => ν.map (fluctuation (magnetization ν) (R j))) μ →
        (∫ ω, ω f * ω g ∂μ.toMeasure) = c) :
    Tendsto (fun r : Scale => ∫ σ, fluctuation (magnetization ν) r σ f *
      fluctuation (magnetization ν) r σ g ∂ν.toMeasure) atTop (𝓝 c) := by
  have ht := tendsto_mixedMoment_of_common he hβ ![f,g] c (by
    intro R μ hR hμ
    simpa only [mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
      hc hR hμ)
  simpa only [mixedMoment_fluctuation,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
