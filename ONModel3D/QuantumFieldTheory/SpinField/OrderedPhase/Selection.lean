module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.Basic

/-! Passing from selected subsequences to all positive real scales. The
selection controls both the law and every mixed moment. Integrability at
indices outside the selected subsequences is required separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {laws : Scale → FieldLaw N} {μ : FieldLaw N}

theorem hasFieldLimit_iff_unique_subseq
    (hI : ∀ R (n : ℕ) (f : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ i, ω (f i)) (laws R).toMeasure)
    (hc : ∀ R : ℕ → Scale, Tendsto R atTop atTop →
      ∃ (k : ℕ → ℕ) (ν : FieldLaw N), StrictMono k ∧
        HasFieldLimit atTop (fun j => laws (R (k j))) ν) :
    HasFieldLimit atTop laws μ ↔
      ∀ R : ℕ → Scale, Tendsto R atTop atTop → ∀ ν : FieldLaw N,
        HasFieldLimit atTop (fun j => laws (R j)) ν → ν = μ := by
  have := fieldLaw_t2Space N
  constructor
  · intro h R hR ν hν
    exact tendsto_nhds_unique hν.1 (h.1.comp hR)
  intro hu
  have hsub (R : ℕ → Scale) (hR : Tendsto R atTop atTop) :
      ∃ k : ℕ → ℕ, HasFieldLimit atTop (fun j => laws (R (k j))) μ := by
    obtain ⟨k,ν,hk,hν⟩ := hc R hR
    have he := hu (R ∘ k) (hR.comp hk.tendsto_atTop) ν hν
    exact ⟨k,he ▸ hν⟩
  refine ⟨tendsto_of_subseq_tendsto ?_,?_⟩
  · intro R hR
    obtain ⟨k,hk⟩ := hsub R hR
    exact ⟨k,hk.1⟩
  intro n f
  obtain ⟨R,hR⟩ := exists_seq_tendsto (atTop : Filter Scale)
  obtain ⟨k,hk⟩ := hsub R hR
  refine ⟨(hk.2 n f).1,fun r => hI r n f,tendsto_of_subseq_tendsto ?_⟩
  intro T hT
  obtain ⟨l,hl⟩ := hsub T hT
  exact ⟨l,(hl.2 n f).2.2⟩

theorem hasFieldLimit_of_weak
    (hI : ∀ R (n : ℕ) (f : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ i, ω (f i)) (laws R).toMeasure)
    (hc : ∀ R : ℕ → Scale, Tendsto R atTop atTop →
      ∃ (k : ℕ → ℕ) (ν : FieldLaw N), StrictMono k ∧
        HasFieldLimit atTop (fun j => laws (R (k j))) ν)
    (hw : Tendsto laws atTop (𝓝 μ)) : HasFieldLimit atTop laws μ := by
  have := fieldLaw_t2Space N
  apply (hasFieldLimit_iff_unique_subseq hI hc).mpr
  intro R hR ν hν
  exact tendsto_nhds_unique hν.1 (hw.comp hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
