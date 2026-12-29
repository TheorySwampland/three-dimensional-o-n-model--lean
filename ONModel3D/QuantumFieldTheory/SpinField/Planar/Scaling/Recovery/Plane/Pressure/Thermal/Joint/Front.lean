module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Facing

/-! The front sheets of two complementary pillows partition the sites
of a single copy of the torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Balance.Heat.Board.Pillow (surface)
open Balance.Heat.Board.Pillow.Port (cut_iff)
open Pillow (Tile target shape gluing)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+)
variable {A B : Finset (Tile N)} (h : ∀ p, p ∈ B ↔ p ∉ A)

def front (x : (surface W H A).Site) : Cell (fullShape W H) :=
  ⟨x.val.tile.1.val,x.val.coord,x.val.valid⟩

theorem front_injective : Function.Injective (front W H (A := A)) := by
  intro x y e
  have hx : x.val.tile.2 = false := x.property
  have hy : y.val.tile.2 = false := y.property
  refine Subtype.ext (Cell.ext (Prod.ext ?_ (hx.trans hy.symm)) fun k => ?_)
  · exact Subtype.ext (congrArg Cell.tile e)
  exact congrArg (fun z => z.coord k) e

theorem front_image (z : Cell (fullShape W H)) (hz : z.tile ∈ A) :
    ∃ x : (surface W H A).Site, front W H x = z :=
  ⟨⟨⟨(⟨z.tile,hz⟩,false),z.coord,z.valid⟩,rfl⟩,rfl⟩

include h in
theorem front_ne (x : (surface W H A).Site) (y : (surface W H B).Site) :
    front W H x ≠ front W H y := by
  intro e
  have ht : x.val.tile.1.val = y.val.tile.1.val := congrArg Cell.tile e
  exact (h _).mp y.val.tile.1.property (ht ▸ x.val.tile.1.property)

def atlas : (surface W H A).Site ⊕ (surface W H B).Site ≃ Cell (fullShape W H) :=
  Equiv.ofBijective (Sum.elim (front W H) (front W H)) (by
    constructor
    · rintro (x|x) (y|y) e
      · exact congrArg Sum.inl (front_injective W H e)
      · exact (front_ne W H h x y e).elim
      · exact (front_ne W H h y x e.symm).elim
      exact congrArg Sum.inr (front_injective W H e)
    intro z
    by_cases hz : z.tile ∈ A
    · obtain ⟨x,hx⟩ := front_image W H z hz
      exact ⟨.inl x,hx⟩
    obtain ⟨x,hx⟩ := front_image W H z ((h _).mpr hz)
    exact ⟨.inr x,hx⟩)

theorem atlas_left (x : (surface W H A).Site) :
    atlas W H h (.inl x) = front W H x := rfl

theorem atlas_right (y : (surface W H B).Site) :
    atlas W H h (.inr y) = front W H y := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
