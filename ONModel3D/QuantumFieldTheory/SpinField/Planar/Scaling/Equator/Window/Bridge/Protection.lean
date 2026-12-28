module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Comparison

/-! For every dyadic inner box, a time potential supported beyond
one fixed enlargement preserves all comparisons valid on graphs
with an intact inner box. Apply this to the ordinary bridge hit
and the actual time mark in the same free volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection

open NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open Record.Contact (around_mem)
open IntegerCharge.Growth.History (State)

theorem projection (ht : Current.BoundedTwist) :
    ∃ L : ℕ, 10 ≤ L ∧ Transit.Projection L := by
  obtain ⟨L,hL,h⟩ := Colour.safe_of_twist ht
  refine ⟨L,hL,?_⟩
  intro i Λ z v hv hs k l c g hkl
  let B := fun x : ↥Λ => x.val - z ∈ box (10 * 2^i)
  let S := fun x : ↥Λ => x.val - z ∉ box (L * 2^i)
  have hb := Root.barrier g B S (h i Λ z)
  refine hb.transfer hv (k := k) (l := l) (c := c) ?_ ?_
  · intro x hx
    exact hs x (around_mem.mpr (Critical.mem_box_norm.mp (not_not.mp hx)))
  intro q hq
  exact hkl q hq.1 hq.2.1 fun x hx => hq.2.2 x (Critical.mem_box_norm.mpr (around_mem.mp hx))

theorem protected_of_twist {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) :
    ∃ L : ℕ, 10 ≤ L ∧ ∃ K : ℝ, 0 < K ∧ Transit.Protected ν L K := by
  obtain ⟨L,hL,h⟩ := projection ht
  exact ⟨L,hL,Transit.protected_of_projection hν ht hL h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection
