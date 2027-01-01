module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Contact

/-! A component of the first contact graph has a connected
parent image. This includes components containing scalar corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Translation.Vacuum
open scoped Classical

variable {I J X : Type} {G : Gas I} {H : Gas X} {S : Finset I}
    {U : I → Finset X} {s t u : Finset X}

variable {F : Gas X} {Y : Type} {K : Gas Y} {p : X → Y} {S' : Finset (Finset X)}

def unionChild {I : Type} (w : Finset (Object I)) := w.biUnion regionOf

def output (p : X → Y) (u : Finset (Object X)) :=
  u.biUnion (Fusion.projected id p)

theorem output_connected
    (hs : ∀ i ∈ S', H.Connected i)
    (hc : ∀ i j, H.clash i j → F.clash i j)
    (hp : ∀ i j, F.clash i j → K.clash (p i) (p j))
    {u : Finset (Object X)}
    (hu : u ∈ Translation.Vacuum.next (graph F) (blocks H) S') :
    K.Connected (output p u) := by
  obtain ⟨ht,he⟩ := mem_filter.mp hu
  have hv := mem_powerset.mp ht
  refine connected he ?_ (fun _ hi _ hj => projected_touch hs hp (hv hi) (hv hj))
  intro i hi
  exact image_connected (region_connected hs (hv hi)) (fun x y h => hp x y (hc x y h))

theorem output_witness
    (hs : ∀ i ∈ S', H.Connected i)
    {u v : Finset (Object X)}
    (hu : u ∈ Translation.Vacuum.next (graph F) (blocks H) S')
    (hv : v ∈ Translation.Vacuum.next (graph F) (blocks H) S')
    (he : (blocks (graph F)).clash u v) :
    ∃ x ∈ unionChild u, ∃ y ∈ unionChild v, F.clash x y := by
  obtain ⟨hi,hu⟩ := mem_filter.mp hu
  obtain ⟨hj,_⟩ := mem_filter.mp hv
  have h : ¬ (graph F).Apart u v := by
    rcases he with rfl|h
    · obtain ⟨i,h⟩ := hu.1
      exact fun ha => ha i h i h ((graph F).self i)
    exact h
  by_contra hn
  refine h fun i h₁ j h₂ h₃ => ?_
  obtain ⟨x,hx,y,hy,hxy⟩ := witness (region_connected hs (mem_powerset.mp hi h₁)).1
    (region_connected hs (mem_powerset.mp hj h₂)).1 h₃
  exact hn ⟨x,mem_biUnion.mpr ⟨i,h₁,hx⟩,y,mem_biUnion.mpr ⟨j,h₂,hy⟩,hxy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
