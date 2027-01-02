module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Regroup

/-! Classify active sets by their exact cell images. Several microscopic sites may occupy one cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset
open scoped Classical

variable {I J R : Type} [DecidableEq J]
    {X Y V : Finset I} {A B : Finset J} (ι : I → J)

def splits (V : Finset I) (A : Finset J) :=
  V.powerset.filter fun X => X.image ι = A

theorem splits_iff : X ∈ splits ι V A ↔ X ⊆ V ∧ X.image ι = A := by
  rw [splits,mem_filter,mem_powerset]

theorem splits_empty (V : Finset I) : splits ι V ∅ = {∅} := by
  ext X
  simp [splits_iff]
  rintro rfl
  exact empty_subset V

def portion (X : Finset I) (A : Finset J) := X.filter fun i => ι i ∈ A

theorem portion_image (h : A ⊆ X.image ι) : (portion ι X A).image ι = A := by
  ext a
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  intro ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (h ha)
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ha⟩,rfl⟩

theorem portion_union [DecidableEq I] (h : X.image ι = A ∪ B) : portion ι X A ∪ portion ι X B = X := by
  ext x
  simp only [portion,mem_union,mem_filter]
  constructor
  · exact fun he => he.elim And.left And.left
  intro hx
  have he := mem_image_of_mem ι hx
  rw [h,mem_union] at he
  exact he.imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)

theorem split_disjoint (h : Disjoint A B) (hx : X.image ι = A) (hy : Y.image ι = B) :
    Disjoint X Y := by
  subst A B
  exact disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp h (mem_image_of_mem ι hi) (mem_image_of_mem ι hj)

theorem first_portion [DecidableEq I] (h : Disjoint A B) (hx : X.image ι = A) (hy : Y.image ι = B) :
    portion ι (X ∪ Y) A = X := by
  subst A B
  ext x
  simp only [portion,mem_filter,mem_union]
  refine ⟨fun he => he.1.resolve_right fun hy =>
    disjoint_left.mp h he.2 (mem_image_of_mem ι hy),fun hx => ?_⟩
  exact ⟨Or.inl hx,mem_image_of_mem ι hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
