module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Finite coordinate families sampled independently given a common
record. The joint conditional kernel takes the product in each fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory ProbabilityTheory

variable {ι C X : Type*} [Fintype ι] [MeasurableSpace C] [MeasurableSpace X]
    (ν : Measure C) (μ : ι → Kernel C X) [∀ i, IsMarkovKernel (μ i)]

def joint : Kernel C (ι → X) where
  toFun c := Measure.pi fun i => μ i c
  measurable' := by
    classical
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (μ := fun c => Measure.pi (fun i => μ i c)) generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ => (μ i).measurable_coe (hs i (Set.mem_univ i))

theorem joint_apply (c : C) : joint μ c = Measure.pi (fun i => μ i c) := rfl

instance : IsMarkovKernel (joint μ) :=
  ⟨fun c => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => μ i c)))⟩

def law : Measure (C × (ι → X)) := ν.compProd (joint μ)

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (law ν μ) :=
  inferInstanceAs (IsProbabilityMeasure (ν.compProd (joint μ)))

theorem law_ae [SFinite ν] {p : C × (ι → X) → Prop} (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂law ν μ, p z) ↔ ∀ᵐ c ∂ν, ∀ᵐ x ∂Measure.pi (fun i => μ i c), p (c,x) := by
  simpa only [law, joint_apply] using (Measure.ae_compProd_iff (μ := ν) (κ := joint μ) hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
