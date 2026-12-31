module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Vacancy

/-! Adding the optional parent corrections produces another
legal packet. Its set of parent sites is the disjoint union
of the two sets of titles. -/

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

def supplement (m : ℕ) (V : Finset (Finset Site)) (A : Finset Site) :=
  V ∪ A.image (marker m)

theorem supplement_output (m : ℕ) (V : Finset (Finset Site)) (A : Finset Site) :
    output m (supplement m V A) = output m V ∪ A := by
  rw [supplement,output,union_biUnion]
  exact congrArg (fun T => output m V ∪ T) (marker_output m A)

theorem supplement_disjoint (ha : Disjoint A (output m V)) :
    Disjoint (A.image (marker m)) V := by
  refine disjoint_left.mpr fun X hx hv => ?_
  obtain ⟨x,hxA,rfl⟩ := mem_image.mp hx
  exact disjoint_left.mp ha hxA (mem_biUnion.mpr ⟨_,hv,
    by rw [marker_title]; exact mem_singleton_self _⟩)

theorem supplement_packet (g : Geometry m H r u δ) (hv : Packet H V)
    (ha : Disjoint A (output m V)) : Packet H (supplement m V A) := by
  have hw := marker_packet g A
  have he : ∀ X ∈ V, ∀ Y ∈ A.image (marker m), ∀ x ∈ X, ∀ y ∈ Y, H < ‖x-y‖ := by
    intro X hX Y hY x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hY
    obtain rfl := mem_singleton.mp hy
    exact marker_apart g (hv.connected X hX)
      (fun h => disjoint_left.mp ha hz (mem_biUnion.mpr ⟨X,hX,h⟩)) hx
  refine ⟨fun X hX => (mem_union.mp hX).elim (hv.connected X) (hw.connected X),?_⟩
  intro X hX Y hY hne x hx y hy
  rcases mem_union.mp hX with hX|hX <;> rcases mem_union.mp hY with hY|hY
  · exact hv.apart _ hX _ hY hne _ hx _ hy
  · exact he X hX Y hY x hx y hy
  · rw [norm_sub_rev]
    exact he Y hY X hX y hy x hx
  · exact hw.apart _ hX _ hY hne _ hx _ hy

theorem supplement_mem (g : Geometry m H r u δ) (hv : V ∈ packets H D)
    (he : ∀ y ∈ M, marker m y ∈ D) (ha : A ⊆ M \ output m V) :
    supplement m V A ∈ packets H D := by
  have hd : Disjoint A (output m V) :=
    disjoint_left.mpr fun _ hx => (mem_sdiff.mp (ha hx)).2
  refine mem_packets.mpr ⟨union_subset (mem_packets.mp hv).1 ?_,
    supplement_packet g (mem_packets.mp hv).2 hd⟩
  exact image_subset_iff.mpr fun y hy => he y (mem_sdiff.mp (ha hy)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
