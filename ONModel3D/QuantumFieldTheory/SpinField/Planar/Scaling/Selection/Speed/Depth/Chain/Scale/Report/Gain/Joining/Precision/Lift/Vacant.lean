module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Supplement

/-! A packet with chosen genuine inputs determines exactly the
remaining free parents. The inverse uses only the registered titles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference
open Acceleration.Register (Geometry Packet title output title_singleton singleton_connected reads)
open Translation.Packet (packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {x y : Site} {A M X : Finset Site}
    {D S V : Finset (Finset Site)}

def Vacant (m : ℕ) (M : Finset Site) (V D : Finset (Finset Site)) : Prop :=
  V ⊆ D ∧ D \ V ⊆ M.image (marker m) ∧
    Disjoint (output m (D \ V)) (output m V)

theorem marked_only (h : D ⊆ M.image (marker m)) :
    output m D ⊆ M ∧ (output m D).image (marker m) = D := by
  let A := M.filter (fun y => marker m y ∈ D)
  have he : A.image (marker m) = D := by
    ext X
    constructor
    · intro hX
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hX
      exact (mem_filter.mp hy).2
    intro hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (h hX)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hX⟩,rfl⟩
  have ht : output m D = A := by rw [← he,marker_output]
  rw [ht]
  exact ⟨filter_subset _ _,he⟩

theorem supplement_recover (ha : A ⊆ M \ output m V) :
    output m (supplement m V A \ V) = A := by
  have hd : Disjoint A (output m V) :=
    disjoint_left.mpr fun _ hy => (mem_sdiff.mp (ha hy)).2
  rw [supplement,union_sdiff_cancel_left (supplement_disjoint hd).symm,marker_output]

theorem supplement_vacant (ha : A ⊆ M \ output m V) :
    Vacant m M V (supplement m V A) := by
  have hd : Disjoint A (output m V) :=
    disjoint_left.mpr fun _ hy => (mem_sdiff.mp (ha hy)).2
  refine ⟨subset_union_left,?_,by rw [supplement_recover ha]; exact hd⟩
  rw [supplement,union_sdiff_cancel_left (supplement_disjoint hd).symm]
  exact image_mono _ (ha.trans sdiff_subset)

theorem Vacant.inside (h : Vacant m M V D) : output m (D \ V) ⊆ M \ output m V :=
  fun _ hy => mem_sdiff.mpr ⟨(marked_only h.2.1).1 hy,disjoint_left.mp h.2.2 hy⟩

theorem Vacant.recover (h : Vacant m M V D) : supplement m V (output m (D \ V)) = D := by
  rw [supplement,(marked_only h.2.1).2,union_sdiff_of_subset h.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
