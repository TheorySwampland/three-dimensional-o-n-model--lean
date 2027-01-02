module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Child

/-! Reflection transports the complete occupied parent set. The same is true
after shrinking a small support when the binary placement is switched. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open scoped Classical

variable {X : Type} {G : Gas X} {f : X → X} {s t : Finset X}
open Grid.Orbit (mirror)
variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {u : Cluster (n*b)}
private theorem child_mem {X : Type} {s : Finset (Object X)} {x : X} :
    x ∈ unionChild s ↔ ∃ i ∈ s, x ∈ regionOf i := mem_biUnion

private theorem image_mem {X Y : Type} {s : Finset (Object X)} {p : X → Y} {y : Y} :
    y ∈ output p s ↔ ∃ x ∈ unionChild s, p x = y := by
  unfold output
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,hi,hy⟩
    obtain ⟨x,hx,he⟩ := mem_image.mp hy
    exact ⟨x,child_mem.mpr ⟨_,hi,hx⟩,he⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨i,hi,hx⟩ := child_mem.mp hx
  exact ⟨i,hi,mem_image_of_mem _ hx⟩

theorem region_moved (t : Cluster n) : unionChild (moved t) = mirror (unionChild t) := by
  ext x
  rw [child_mem,mirror,mem_image]
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [region_map] at hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨z,child_mem.mpr ⟨j,hj,hz⟩,rfl⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨i,hi,he⟩ := child_mem.mp hz
  exact ⟨_,mem_image_of_mem _ hi,(region_map i).symm ▸ Orbit.mirror_member he⟩

theorem output_moved (hb : 0 < b) (u : Cluster (n*b)) :
    output (Cell.parent hb) (moved u) = mirror (output (Cell.parent hb) u) := by
  have he (s : Cluster (n*b)) : output (Cell.parent hb) s =
      (unionChild s).image (Cell.parent hb) :=
    Finset.ext fun _ => image_mem.trans mem_image.symm
  rw [he,he,region_moved,Orbit.mirror_parent]

theorem shrink_moved {u : Cluster n} (h : shrink b u) : shrink b (moved u) := by
  obtain ⟨i,rfl,hi,hs⟩ := h
  exact ⟨mirror i,image_singleton ..,Orbit.mirror_nonempty hi,by rwa [Orbit.mirror_card]⟩

theorem seat_moved (a : Bool → Anchor (n*b)) (hp : Orbit.Paired a) (e : Bool)
    (hb : 0 < b) (u : Cluster (n*b)) :
    seat (a (!e)) hb (moved u) = mirror (seat (a e) hb u) := by
  by_cases h : shrink b u
  · obtain ⟨i,rfl,hi,hs⟩ := h
    rw [moved,image_singleton]
    exact Orbit.target_small a hp e hb hi hs
  have h' : ¬ shrink b (moved u) := fun h' => h ((moved_twice u) ▸ shrink_moved h')
  rw [seat,dite_eq_right h',seat,dite_eq_right h,output_moved]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection
end
