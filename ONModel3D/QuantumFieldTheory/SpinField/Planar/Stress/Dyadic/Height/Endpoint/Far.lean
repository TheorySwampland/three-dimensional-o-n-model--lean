module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Distance

/-! # Averaging a long-edge variation over a complete layer

The two finite windows and the isolated coordinate are fixed for the
chosen tuple. All the private coefficients and the phase are averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Distance (Profile Budget)
open NonGaussian Posterior

variable {I : Type} [Fintype I] {n : ℕ}

theorem mean_distance (ν : Grid.Law) {M : ℝ} {T : Profile → Grid.Table I}
    (hT : Grid.MeasurablePlan M T) (i : Fin n → I) (b : Fin n → Axis) (k : Fin n)
    {A B : Finset Site}
    (ha : ∀ x, DependsOn (record (T x).signal (T x).velocity (i k) (b k)) (A : Set Site))
    (hb : ∀ x l, l ≠ k →
      DependsOn (record (T x).signal (T x).velocity (i l) (b l)) (B : Set Site))
    {m : ℕ} {D E : ℝ} (hE : 0 ≤ E)
    (hI : Budget m D (fun x => 2 * Height.Endpoint.spinInformation ν (fixed_signal hT x) A B) E) :
    (∫ ω, distance (T (Height.level m D ω)) ν i b k ∂Height.law.toMeasure) ≤ E := by
  obtain ⟨V,R,C,hV,hR,hf,hp⟩ := hI
  apply Height.Distance.mean_le hE
  refine (Height.Distance.mean_square m D hV hR (distance_test ν hT i b k)
    (G := fun x => 2 * Height.Endpoint.spinInformation ν (fixed_signal hT x) A B) ?_ hf).trans hp
  exact fun x => Height.Endpoint.distance_squared ν (fixed_signal hT x) (fixed_velocity hT x)
    i b k (ha x) (hb x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim
end
