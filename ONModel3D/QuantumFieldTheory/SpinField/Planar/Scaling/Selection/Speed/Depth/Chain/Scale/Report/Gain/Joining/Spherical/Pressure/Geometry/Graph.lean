module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Union

/-! Use the actual child supports to test proximity, including
marked scalar clusters. Empty ghost labels are never registered. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Translation.Vacuum
open scoped Classical

variable {I J X : Type} {G : Gas I} {H : Gas X} {S : Finset I}
    {U : I → Finset X} {s t u : Finset X}

abbrev Object (X : Type) := Atom (Finset X)

def regionOf (i : Object X) : Finset X := region id i

def graph (H : Gas X) : Gas (Object X) where
  clash i j := (regionOf i).Nonempty → (regionOf j).Nonempty →
    ¬ H.Apart (regionOf i) (regionOf j)
  self i hi _ ha := by
    obtain ⟨x,hx⟩ := hi
    exact ha x hx x hx (H.self _)
  symm h hi hj ha := h hj hi ha.flip

theorem adjacent {F : Gas X} (hc : ∀ i j, H.clash i j → F.clash i j)
    {s t : Finset X} (ht : t.Nonempty) (he : (blocks H).clash s t) : ¬ F.Apart s t := by
  intro ha
  rcases he with rfl|he
  · obtain ⟨i,hi⟩ := ht
    exact ha i hi i hi (F.self _)
  exact he fun i hi j hj hij => ha i hi j hj (hc _ _ hij)

theorem tracks {F : Gas X} (hc : ∀ i j, H.clash i j → F.clash i j) :
    Tracks (blocks H) (graph F) where
  pair he _ hj := adjacent hc hj he
  mark := by
    intro i j t hi he _ hj ha
    exact adjacent hc hj he (ha.restrict (subset_biUnion_of_mem id hi) (Subset.refl j))

theorem witness {i j : Object X}
    (hi : (regionOf i).Nonempty) (hj : (regionOf j).Nonempty)
    (he : (graph H).clash i j) :
    ∃ x ∈ regionOf i, ∃ y ∈ regionOf j, H.clash x y := by
  by_contra hn
  exact he hi hj fun x hx y hy hxy => hn ⟨x,hx,y,hy,hxy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
