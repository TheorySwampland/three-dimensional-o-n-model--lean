module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Variation

/-! Boundary and deletion estimates from information on four local coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory


open StatisticalMechanics InformationTheory
open scoped ProbabilityTheory ENNReal

variable {I J : Type} [Fintype I] [Fintype J] {ν : Law} {d : ℝ}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {T : J × Fin 2 → Observable} {W : J → Axis → Fin 2 → Observable}

abbrev Source (I : Type) := SpinConfiguration 2 × (I × Fin 2 → ℝ)

def baseRecords (ν : Law) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis) :
    Kernel (Source I) Record :=
  records (P := fun _ => ν) (Kernel.const _ ν.toMeasure) (fun _ => rfl)
    hS hV i b (p := id) measurable_id

def boundaryRecords (Λ : Finset Site) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis) :
    Kernel (Source I) Record :=
  records (P := fun p : Source I => updateLaw betaChi Λ p.1)
    ((specification 2 betaChi Λ).comap Prod.fst measurable_fst) (fun _ => rfl)
    hS hV i b (p := id) measurable_id

def boundaryInformation (ν : Law) (r : ℕ) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis) : ℝ≥0∞ :=
  let μ := ν.toMeasure.prod (noise I)
  klDiv (μ ⊗ₘ boundaryRecords (box (r - 1)) hS hV i b)
    (μ ⊗ₘ baseRecords ν hS hV i b)

theorem boundaryDistance_le (ν : Law) (r : ℕ) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : I) (b : Axis)
    (hd : 0 ≤ d) (hk : boundaryInformation ν r hS hV i b ≤ ENNReal.ofReal (d^2 / 2)) :
    Mesh.Chain.Table.boundaryDistance ν r S V i b ≤ d := by
  unfold Mesh.Chain.Table.boundaryDistance
  simp_rw [tvDist_comm]
  exact score_variation_le (ρ := ν.toMeasure.prod (noise I))
    (κ := (specification 2 betaChi (box (r - 1))).comap Prod.fst measurable_fst)
    (P := fun p : Source I => updateLaw betaChi (box (r - 1)) p.1)
    (η := Kernel.const (Source I) ν.toMeasure) (P' := fun _ => ν)
    (p := id) (q := id) (fun _ => rfl) (fun _ => rfl) hS hV hS hV i i b
    measurable_id measurable_id (.of_forall fun _ _ => rfl) hd hk

def retainedRecords (ν : Law) (e : Option J ≃ I)
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (j : J) (b : Axis) : Kernel (Source I) Record :=
  records (P := fun _ => ν) (Kernel.const _ ν.toMeasure) (fun _ => rfl)
    hT hW j b (omitReport_preserving ν e).measurable

def eraseInformation (ν : Law) (e : Option J ≃ I)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (j : J) (b : Axis) : ℝ≥0∞ :=
  let μ := ν.toMeasure.prod (noise I)
  klDiv (μ ⊗ₘ baseRecords ν hS hV (e (some j)) b)
    (μ ⊗ₘ retainedRecords ν e hT hW j b)

theorem eraseDistance_le (ν : Law) (e : Option J ≃ I)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (j : J) (b : Axis) (he : ∀ c, S (e (some j),c) = T (j,c))
    (hd : 0 ≤ d) (hk : eraseInformation ν e hS hV hT hW j b ≤ ENNReal.ofReal (d^2 / 2)) :
    eraseDistance ν e S V T W j b ≤ d := by
  refine score_variation_le (ρ := ν.toMeasure.prod (noise I))
    (κ := Kernel.const (Source I) ν.toMeasure) (P := fun _ => ν)
    (η := Kernel.const (Source I) ν.toMeasure) (P' := fun _ => ν)
    (p := id) (q := omitReport e) (fun _ => rfl) (fun _ => rfl) hS hV hT hW
    (e (some j)) j b measurable_id (omitReport_preserving ν e).measurable ?_ hd hk
  refine Filter.Eventually.of_forall fun u c => ?_
  simp only [output, he, id_eq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
