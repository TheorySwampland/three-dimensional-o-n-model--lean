module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Mean

/-! # Retained tuples without a common root

For a variation estimate only the measured tuple has to agree. This
also covers the large and punctured tables when their designated root
labels differ or the deleted row lies close to a root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open NonGaussian Posterior ProbabilityTheory Height.Endpoint
open scoped ENNReal ProbabilityTheory

variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}

theorem variation_matching (ν : Grid.Law) (e : J ↪ I)
    {T : Grid.Table I} {U : Grid.Table J}
    (hS : ∀ u, Measurable (T.signal u)) (hT : ∀ u, Measurable (U.signal u))
    (hW : ∀ i b c, Measurable (U.velocity i b c))
    (i : Fin n → J) (b : Fin n → Axis)
    (he : Cluster.tuple T.signal T.velocity (e ∘ i) b = Cluster.tuple U.signal U.velocity i b)
    {B : Finset Site} (hd : DependsOn (Cluster.tuple U.signal U.velocity i b) (B : Set Site)) :
    ENNReal.ofReal ((variation T U e ν i b)^2) ≤ 2 * spinInformation ν e hS hT B := by
  let F := Cluster.tuple U.signal U.velocity i b
  have hm : Measurable F := Cluster.measurable_tuple hT hW i b
  have : IsMarkovKernel ((base ν hS).map F) := Kernel.IsMarkovKernel.map _ hm
  have : IsMarkovKernel ((keep ν e hT).map F) := Kernel.IsMarkovKernel.map _ hm
  have hp := Height.Endpoint.project (ν.toMeasure.prod (Grid.noise I))
    (base ν hS) (keep ν e hT) hm hd
  apply Height.Distance.square_le (integral_nonneg fun _ => tvDist_nonneg)
  intro d hd' hI
  have hv := conditional_variation_le hd' (hp.trans hI)
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hv
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Kernel.map_apply _ hm,Cluster.joint,image,he]
  rfl

open Height.Distance (Budget Profile)

theorem mean_matching (ν : Grid.Law) (e : J ↪ I)
    {T : Profile → Grid.Table I} {U : Profile → Grid.Table J} {M L : ℝ}
    (hT : Grid.MeasurablePlan M T) (hU : Grid.MeasurablePlan L U)
    (i : Fin n → J) (b : Fin n → Axis)
    (he : ∀ x, Cluster.tuple (T x).signal (T x).velocity (e ∘ i) b =
      Cluster.tuple (U x).signal (U x).velocity i b)
    {B : Finset Site}
    (hd : ∀ x, DependsOn (Cluster.tuple (U x).signal (U x).velocity i b) (B : Set Site))
    {k : ℕ} {D E : ℝ} (hE : 0 ≤ E)
    (hI : Budget k D (fun x =>
      2 * spinInformation ν e (fixed_signal hT x) (fixed_signal hU x) B) E) :
    (∫ ω, variation (T (Height.level k D ω)) (U (Height.level k D ω)) e ν i b
      ∂Height.law.toMeasure) ≤ E := by
  obtain ⟨V,R,C,hV,hR,hf,hp⟩ := hI
  apply Height.Distance.mean_le hE
  refine (Height.Distance.mean_square k D hV hR (variation_test ν e hT hU i b)
    (G := fun x => 2 * spinInformation ν e (fixed_signal hT x) (fixed_signal hU x) B) ?_ hf).trans hp
  exact fun x => variation_matching ν e (fixed_signal hT x) (fixed_signal hU x)
    (fixed_velocity hU x) i b (he x) (hd x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim
end
