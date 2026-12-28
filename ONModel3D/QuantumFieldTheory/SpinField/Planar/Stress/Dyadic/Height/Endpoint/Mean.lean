module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Report

/-! # Averaging the retained-table variation over the private layer

One spin endpoint works for the chosen tuple for all extended doses.
Other random inputs can be fixed throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Distance NonGaussian Posterior

variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}

/-- The profile argument is unrestricted so the same measurable families
can be used both on the physical layer and on the extended doses. -/
theorem mean_variation (ν : Grid.Law) (e : J ↪ I) {M L : ℝ}
    {T : Profile → Grid.Table I} {U : Profile → Grid.Table J}
    (hT : Grid.MeasurablePlan M T) (hU : Grid.MeasurablePlan L U)
    (ht : ∀ x, Trim (T x) (U x) e L) (i : Fin n → J) (b : Fin n → Axis)
    {B : Finset Site}
    (hd : ∀ x, DependsOn (Cluster.tuple (U x).signal (U x).velocity i b) (B : Set Site))
    {k : ℕ} {D E : ℝ} (hE : 0 ≤ E)
    (hI : Budget k D (fun x =>
      2 * spinInformation ν e (fixed_signal hT x) (fixed_signal hU x) B) E) :
    (∫ ω, variation (T (Height.level k D ω)) (U (Height.level k D ω)) e ν i b
      ∂Height.law.toMeasure) ≤ E := by
  obtain ⟨V,R,C,hV,hR,hf,hp⟩ := hI
  apply Height.Distance.mean_le hE
  refine (mean_square k D hV hR (variation_test ν e hT hU i b)
    (G := fun x => 2 * spinInformation ν e (fixed_signal hT x) (fixed_signal hU x) B) ?_ hf).trans hp
  exact fun x => (ht x).variation_squared ν (fixed_signal hT x) (fixed_velocity hT x)
    (fixed_signal hU x) i b (hd x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim
end
