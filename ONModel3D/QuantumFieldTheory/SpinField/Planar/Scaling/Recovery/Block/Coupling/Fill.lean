module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Match
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Complete a matched subprobability to a coupling with the given
two marginals, then disintegrate over the first coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem fill {π : Measure (A × B)} {t : ℝ≥0∞} (hl : π.fst = t • μ) (hr : π.snd ≤ ν)
    {U : Set (A × B)} (hu : π U = 0) :
    ∃ ρ : Measure (A × B), ρ.fst = μ ∧ ρ.snd = ν ∧ ρ U ≤ 1 - t := by
  have h₁ : π univ = t := by
    rw [← Measure.fst_univ,hl,smul_apply,smul_eq_mul,measure_univ,mul_one]
  have h₂ : t ≤ 1 := h₁.symm.trans_le
    ((Measure.snd_univ (ρ := π)).symm.trans_le ((hr univ).trans_eq measure_univ))
  let η := ν - π.snd
  have : IsFiniteMeasure π.snd := isFiniteMeasure_of_le ν hr
  have hη : η univ = 1 - t := by
    rw [show η = ν - π.snd from rfl,Measure.sub_apply MeasurableSet.univ hr,
      measure_univ,Measure.snd_univ,h₁]
  refine ⟨π + μ.prod η,?_,?_,?_⟩
  · rw [Measure.fst_add,hl,Measure.fst,Measure.map_fst_prod,hη,
      ← add_smul,add_tsub_cancel_of_le h₂,one_smul]
  · rw [Measure.snd_add,Measure.snd_prod,add_comm]
    exact Measure.sub_add_cancel_of_le hr
  rw [add_apply,hu,zero_add]
  exact (measure_mono (subset_univ _)).trans_eq (by
    rw [← univ_prod_univ,Measure.prod_prod,measure_univ,hη,one_mul])

variable {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    [StandardBorelSpace B] [Nonempty B] {f : A → I} {g : B → I} {t : ℝ}

theorem couple (hf : Measurable f) (hg : Measurable g) (ht : 0 ≤ t)
    (hm : ∀ i, t * μ.real {x | f x = i} ≤ ν.real {y | g y = i}) :
    ∃ κ : Kernel A B, IsMarkovKernel κ ∧ (μ ⊗ₘ κ).snd = ν ∧
      (μ ⊗ₘ κ) {p | f p.1 ≠ g p.2} ≤ 1 - ENNReal.ofReal t := by
  obtain ⟨ρ,hρ,hν,hm⟩ := fill (left hf ht hm) (right hg ht hm) (agreement hf hg μ ν t)
  have : IsProbabilityMeasure ρ := ⟨by rw [← Measure.fst_univ,hρ,measure_univ]⟩
  refine ⟨ρ.condKernel,inferInstance,?_⟩
  have hx : μ ⊗ₘ ρ.condKernel = ρ := hρ ▸ Measure.disintegrate ρ ρ.condKernel
  rw [hx]
  exact ⟨hν,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling
end
