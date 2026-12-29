module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.One.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Grid

/-! The three retained rectangles share a common internal weight.
The full cell restores the removed rectangle and its four adjacent seams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board Balance.Heat.Board.Space
open Pressure.Thermal.Pillow (Tile)
open scoped Classical

set_option synthInstance.maxSize 1024

variable (d a u c : ℕ+) {n : ℕ} {S : ℕ+}

local notation "W" => Defect.Cell.split d a
local notation "H" => Defect.Cell.split u c
local notation "E" => Defect.Cell.tiles true
local notation "J" => Tile Defect.Cell.size

def singleEnds (v : Pillow.Pieces W H E n S.val) : Ends n S d u :=
  ⟨fun s => vertical (v xPart) (!s), fun s => horizontal (v yPart) (!s)⟩

def singleBase (v : Pillow.Pieces W H E n S.val) : ℝ :=
  body (v xPart) * body (v yPart) * body (v cornerPart) *
    (Space.join (horizontal (v xPart) true) (horizontal (v cornerPart) false) *
      Space.join (horizontal (v cornerPart) true) (horizontal (v xPart) false)) *
    (Space.join (vertical (v yPart) true) (vertical (v cornerPart) false) *
      Space.join (vertical (v cornerPart) true) (vertical (v yPart) false))

private theorem full_product (f : J → ℝ) :
    (∏ i, f i) = f (0, 0) * (f (1, 0) * (f (0, 1) * f (1, 1))) := by
  have hu : (Finset.univ : Finset J) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  have h₀ : ((0, 0) : J) ∉ ({(1, 0), (0, 1), (1, 1)} : Finset J) := by decide
  have h₁ : ((1, 0) : J) ∉ ({(0, 1), (1, 1)} : Finset J) := by decide
  have h₂ : ((0, 1) : J) ∉ ({(1, 1)} : Finset J) := by decide
  rw [hu, Finset.prod_insert h₀, Finset.prod_insert h₁, Finset.prod_insert h₂, Finset.prod_singleton]

set_option maxHeartbeats 1000000 in
theorem single_full (v : All W H n S) :
    let U : Pillow.Pieces W H E n S.val := fun i => v i.val
    full v = singleBase d a u c (S := S) U * removed (v (0, 0)) (singleEnds d a u c U) := by
  intro U
  rw [full, full_product]
  let A := v (0, 0)
  let X := v (1, 0)
  let Y := v (0, 1)
  let Z := v (1, 1)
  change
    (body A * Space.join (vertical A true) (vertical X false) *
        Space.join (horizontal A true) (horizontal Y false)) *
      ((body X * Space.join (vertical X true) (vertical A false) *
          Space.join (horizontal X true) (horizontal Z false)) *
        ((body Y * Space.join (vertical Y true) (vertical Z false) *
            Space.join (horizontal Y true) (horizontal A false)) *
          (body Z * Space.join (vertical Z true) (vertical Y false) *
            Space.join (horizontal Z true) (horizontal X false)))) = _
  have hx := Space.join_comm (vertical X true) (vertical A false)
  have hy := Space.join_comm (horizontal Y true) (horizontal A false)
  rw [hx, hy]
  simp only [U, singleBase, removed, singleEnds, Fintype.prod_bool, Bool.not_false, Bool.not_true,
    xPart, yPart, cornerPart]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
