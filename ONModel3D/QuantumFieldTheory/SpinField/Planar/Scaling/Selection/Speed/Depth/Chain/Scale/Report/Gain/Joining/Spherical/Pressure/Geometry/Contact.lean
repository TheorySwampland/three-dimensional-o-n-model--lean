module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Parent

/-! Every proximity edge is witnessed on the projected support.
This yields the needed neighborhood estimate before registration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Translation.Vacuum
open scoped Classical

variable {I J X : Type} {G : Gas I} {H : Gas X} {S : Finset I}
    {U : I → Finset X} {s t u : Finset X}

variable {F : Gas X} {Y : Type} {K : Gas Y} {p : X → Y} {S' : Finset (Finset X)}

theorem projected_touch
    (hs : ∀ i ∈ S', H.Connected i)
    (hp : ∀ i j, F.clash i j → K.clash (p i) (p j))
    {i j : Object X} (hi : i ∈ atoms (blocks H) S') (hj : j ∈ atoms (blocks H) S')
    (he : (graph F).clash i j) :
    ¬ K.Apart (Fusion.projected id p i) (Fusion.projected id p j) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := witness (region_connected hs hi).1 (region_connected hs hj).1 he
  exact fun ha => ha _ (mem_image_of_mem p hx) _ (mem_image_of_mem p hy) (hp x y hxy)

theorem projected_reach
    (hs : ∀ i ∈ S', H.Connected i)
    (hp : ∀ i j, F.clash i j → K.clash (p i) (p j))
    {N : Y → Finset Y} (hn : ∀ i j, K.clash i j → j ∈ N i)
    (i : Object X) (hi : i ∈ atoms (blocks H) S')
    (j : Object X) (hj : j ∈ atoms (blocks H) S')
    (he : (graph F).clash i j) :
    ∃ x ∈ Fusion.projected id p i, ∃ y ∈ N x, y ∈ Fusion.projected id p j := by
  by_contra hr
  exact projected_touch hs hp hi hj he fun x hx y hy hxy => hr ⟨x,hx,y,hn x y hxy,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
