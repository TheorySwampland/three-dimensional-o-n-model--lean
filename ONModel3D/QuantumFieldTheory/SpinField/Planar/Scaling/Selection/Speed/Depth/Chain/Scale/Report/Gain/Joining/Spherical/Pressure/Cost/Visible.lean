module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Labels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Gather

/-! A scalar atom uses its entire support in the budget, and has no occupied graph positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

def visible {X : Type} : Object X → Finset X
  | .inl i => i
  | .inr _ => ∅

theorem visible_subset {X : Type} (i : Object X) : visible i ⊆ regionOf i := by
  rcases i with i|i
  · exact Subset.rfl
  exact empty_subset _

theorem visible_apart {X : Type} {H : Gas X} {T : Finset (Finset X)}
    {v : Finset (Object X)} (h : admitted (blocks H) T v)
    {i j : Object X} (hi : i ∈ v) (hj : j ∈ v) (he : i ≠ j) :
    H.Apart (visible i) (visible j) := by
  intro x hx y hy hc
  rcases i with i|i
  case inr => exact notMem_empty x hx
  rcases j with j|j
  case inr => exact notMem_empty y hy
  exact he (congrArg Sum.inl (((blocks H).mem_families.mp h.1).2
    i (mem_toLeft.mpr hi) j (mem_toLeft.mpr hj) (.inr fun h' => h' x hx y hy hc)))

theorem pieces_connected (hu : u ∈ source n b A ha) (i : u) :
    (contact (n*b) A ha).Connected (regionOf i.val) :=
  region_connected active_connected (mem_powerset.mp (mem_filter.mp hu).1 i.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
