module

public import ONModel3D.QuantumFieldTheory.SpinField.Definition
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.ProductMeasure

/-! # Joint realization over a common magnetic limit

Take independent samples of the kernels conditionally on the
limiting field. The joint law retains every prescribed coupling
between a sample and the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

theorem measurable_product (κ : I → Kernel X Ω) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun x => Measure.infinitePi (fun i => κ i x)) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => Measurable fun x => Measure.infinitePi (fun i => κ i x) t)
    (s := squareCylinders fun _ : I => {s : Set Ω | MeasurableSet s})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => MeasurableSet.univ)) (by simp) ?_ ?_ ?_
  · rintro _ ⟨s,t,ht,rfl⟩
    have hm (i : I) : MeasurableSet (t i) := ht i (Set.mem_univ _)
    simp_rw [Measure.infinitePi_pi _ (fun i _ => hm i)]
    exact Finset.measurable_fun_prod _ fun i _ => (κ i).measurable_coe (hm i)
  · intro t ht h
    simpa only [measure_compl ht (measure_ne_top _ _),measure_univ] using
      Measurable.const_sub h (1 : ℝ≥0∞)
  · intro f hd hf h
    simpa only [measure_iUnion hd hf] using Measurable.tsum h

theorem assemble (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : I → Kernel X Ω) [∀ i, IsMarkovKernel (κ i)] :
    ∃ ρ : Measure (X × (I → Ω)), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = μ ∧ ∀ i, ρ.map (fun p => (p.1,p.2 i)) = μ ⊗ₘ κ i := by
  let K : Kernel X (I → Ω) :=
    ⟨fun x => Measure.infinitePi (fun i => κ i x),measurable_product κ⟩
  have : IsMarkovKernel K := ⟨fun x => by
    change IsProbabilityMeasure (Measure.infinitePi (fun i => κ i x))
    infer_instance⟩
  refine ⟨μ ⊗ₘ K,inferInstance,Measure.fst_compProd μ K,fun i => ?_⟩
  let e : (I → Ω) → Ω := Function.eval i
  have he : Measurable e := measurable_pi_apply i
  have hk : K.map e = κ i := by
    refine Kernel.ext fun x => ?_
    rw [Kernel.map_apply K he]
    exact (measurePreserving_eval_infinitePi (fun j => κ j x) i).map_eq
  exact (Measure.compProd_map (μ := μ) (κ := K) he).symm.trans (by rw [hk])

theorem join (μ : FieldLaw 2) (κ : ℕ → Kernel (Field 2) (SpinConfiguration 2))
    [∀ n, IsMarkovKernel (κ n)] :
    ∃ ρ : Measure (Field 2 × (ℕ → SpinConfiguration 2)), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = μ.toMeasure ∧
      ∀ n, ρ.map (fun p => (p.1,p.2 n)) = μ.toMeasure ⊗ₘ κ n :=
  assemble μ.toMeasure κ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling
end
