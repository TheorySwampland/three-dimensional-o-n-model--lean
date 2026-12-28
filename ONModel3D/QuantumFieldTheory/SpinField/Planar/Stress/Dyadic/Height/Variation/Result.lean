module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Outcome
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Comparison

/-! # Variation after any set of additional Gaussian reports

The retained table is conditioned on throughout. Its own signals can
use arbitrary spins. Only the additional signals must be determined
by the second endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Root

variable {I J E : Type} [Fintype I] [Fintype J]
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    {S : I × Fin 2 → Observable} {T : J × Fin 2 → Observable}
    {F : SpinConfiguration 2 → E}

omit [Fintype I] [Fintype J] in
theorem output_restrict (e : J ↪ I) (he : ∀ j c, T (j,c) = S (e j,c)) (p : Source I) :
    output T (Trim.restrict e p) = Trim.noise e (output S p) := by
  funext ⟨j,c⟩
  change T (j,c) p.1 + p.2 (e j,c) = S (e j,c) p.1 + p.2 (e j,c)
  rw [he]

theorem projected (ν : Grid.Law) (e : J ↪ I)
    (hS : ∀ u, Measurable (S u)) (hT : ∀ u, Measurable (T u))
    (he : ∀ j c, T (j,c) = S (e j,c)) (hF : Measurable F) {A B : Finset Site}
    (ha : DependsOn F (A : Set Site))
    (hb : ∀ i, i ∉ Set.range e → ∀ c, DependsOn (S (i,c)) (B : Set Site)) :
    (∫ p, tvDist (image ν S (output S p) F) (image ν T (output T (Trim.restrict e p)) F)
      ∂ν.toMeasure.prod (Grid.noise I)) ≤ Endpoint.tv ν T A B := by
  obtain ⟨g,hg,hd,hv⟩ := witness ν e hS hT hF ha
  simp only [output_restrict e he,hv]
  exact (mean_of_test ν e hS hT hg).trans_le (compare_mean ν e hS hT he hd hb hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
