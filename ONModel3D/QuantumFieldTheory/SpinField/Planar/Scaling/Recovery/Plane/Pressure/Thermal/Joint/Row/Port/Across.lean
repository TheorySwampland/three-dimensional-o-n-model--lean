module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Equiv

/-! Facing ports in the positive sheet are one lattice step apart in
the flattened coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open Balance.Heat.Board.Pillow (surface)
open Pressure.Thermal.Pillow (Tile)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) {A B : Finset (Tile N)}
    (h : ∀ p, p ∈ B ↔ p ∉ A)

theorem port_step (x : (surface W H A).Cut 0) (hx : (surface W H A).side x.val = false) :
    wholeEquiv W H (front W H ((surface W H B).bind 0 (pairing W H h 0 x))) =
      wholeEquiv W H (front W H ((surface W H A).bind 0 x)) + (1,0) := by
  let z : (surface W H A).Site := ⟨x.val,hx⟩
  have hb : (surface W H A).bind 0 x = z :=
    Subtype.ext ((surface W H A).origin_left hx)
  have hf := front_across W H h 0 z x.property
  change (whole W H).step 0 (front W H z) =
    front W H ((surface W H B).bind 0 (pairing W H h 0 x)) at hf
  rw [hb,← hf]
  exact whole_step W H 0 (front W H z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
