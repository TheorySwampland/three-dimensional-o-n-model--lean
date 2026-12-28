module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Posterior

/-! # Local information carried by a signal row

The true exterior and the retained report use the same source variables
as the comparison of score laws. The projected spin window is free to
depend on the row, with no cardinality prefactor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

variable {I K : Type} [Fintype I] [Fintype K]
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {T : K × Fin 2 → Observable} {W : K → Axis → Fin 2 → Observable}

def base (ν : Grid.Law) (hS : ∀ u, Measurable (S u)) :
    Kernel (Source I) (SpinConfiguration 2) :=
  posteriorKernel (P := fun _ => ν) (Kernel.const _ ν.toMeasure)
    (fun _ => rfl) hS (q := id) measurable_id

def wall (r : ℕ) (hS : ∀ u, Measurable (S u)) :
    Kernel (Source I) (SpinConfiguration 2) :=
  posteriorKernel (P := fun p : Source I => updateLaw betaChi (box (r-1)) p.1)
    ((specification 2 betaChi (box (r-1))).comap Prod.fst measurable_fst)
    (fun _ => rfl) hS (q := id) measurable_id

def retained (ν : Grid.Law) (e : Option K ≃ I) (hT : ∀ u, Measurable (T u)) :
    Kernel (Source I) (SpinConfiguration 2) :=
  posteriorKernel (P := fun _ => ν) (Kernel.const _ ν.toMeasure)
    (fun _ => rfl) hT (omitReport_preserving ν e).measurable

instance base_markov (ν : Grid.Law) (hS : ∀ u, Measurable (S u)) :
    IsMarkovKernel (base ν hS) := by
  exact posterior_markov (P := fun _ => ν) (Kernel.const _ ν.toMeasure)
    (fun _ => rfl) hS (q := id) measurable_id

instance wall_markov (r : ℕ) (hS : ∀ u, Measurable (S u)) :
    IsMarkovKernel (wall r hS) := by
  exact posterior_markov (P := fun p : Source I => updateLaw betaChi (box (r-1)) p.1)
    ((specification 2 betaChi (box (r-1))).comap Prod.fst measurable_fst)
    (fun _ => rfl) hS (q := id) measurable_id

instance retained_markov (ν : Grid.Law) (e : Option K ≃ I) (hT : ∀ u, Measurable (T u)) :
    IsMarkovKernel (retained ν e hT) := by
  exact posterior_markov (P := fun _ => ν) (Kernel.const _ ν.toMeasure)
    (fun _ => rfl) hT (omitReport_preserving ν e).measurable

theorem base_map (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis) :
    baseRecords ν hS hV i b = (base ν hS).map (record S V i b) := by
  apply Kernel.ext
  intro u
  rw [Kernel.map_apply _ (measurable_record hS hV i b)]
  rfl

def boundary (ν : Grid.Law) (r : ℕ) (hS : ∀ u, Measurable (S u)) (B : Finset Site) : ℝ≥0∞ :=
  information (ν.toMeasure.prod (Grid.noise I)) (wall r hS) (base ν hS) B

def deletion (ν : Grid.Law) (e : Option K ≃ I) (hS : ∀ u, Measurable (S u))
    (hT : ∀ u, Measurable (T u)) (B : Finset Site) : ℝ≥0∞ :=
  information (ν.toMeasure.prod (Grid.noise I)) (base ν hS) (retained ν e hT) B

theorem boundary_le (ν : Grid.Law) (r : ℕ) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis) {B : Finset Site}
    (hs : ∀ c, DependsOn (S (i,c)) (B : Set Site))
    (hv : ∀ c, DependsOn (V i b c) (B : Set Site)) :
    boundaryInformation ν r hS hV i b ≤ boundary ν r hS B := by
  have hw : boundaryRecords (box (r-1)) hS hV i b = (wall r hS).map (record S V i b) := by
    apply Kernel.ext
    intro u
    rw [Kernel.map_apply _ (measurable_record hS hV i b)]
    rfl
  rw [boundaryInformation,hw,base_map]
  exact project (ν.toMeasure.prod (Grid.noise I)) (wall r hS) (base ν hS)
    (measurable_record hS hV i b) (record_depends hs hv)

theorem deletion_le (ν : Grid.Law) (e : Option K ≃ I) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (hT : ∀ u, Measurable (T u))
    (hW : ∀ i b j, Measurable (W i b j)) (j : K) (b : Axis) {B : Finset Site}
    (he : ∀ c, S (e (some j),c) = T (j,c)) (hh : ∀ c, V (e (some j)) b c = W j b c)
    (hs : ∀ c, DependsOn (T (j,c)) (B : Set Site))
    (hv : ∀ c, DependsOn (W j b c) (B : Set Site)) :
    eraseInformation ν e hS hV hT hW j b ≤ deletion ν e hS hT B := by
  have hx : record S V (e (some j)) b = record T W j b := by
    funext σ c
    simp only [record,he,hh]
  have hr : retainedRecords ν e hT hW j b = (retained ν e hT).map (record T W j b) := by
    apply Kernel.ext
    intro u
    rw [Kernel.map_apply _ (measurable_record hT hW j b)]
    rfl
  rw [eraseInformation,base_map,hr,hx]
  exact project (ν.toMeasure.prod (Grid.noise I)) (base ν hS) (retained ν e hT)
    (measurable_record hT hW j b) (record_depends hs hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
