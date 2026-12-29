module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow

/-! Reflection of the two coordinate sheets of a glued pillow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal (Cell Gluing flip flip_valid flip_involutive)
open Pressure.Thermal.Pillow (Tile shape gluing advance reflect target)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N))

local notation "D" => shape W H keep
local notation "G" => gluing W H keep
local notation "X" => Cell D

/-- Switch sheets and reverse both within-tile coordinates. -/
def mirror : X ≃ X := by
  let reverse (x : X) : X :=
    { tile := (x.tile.1, !x.tile.2)
      coord := fun k => flip true (D x.tile k).val (x.coord k)
      valid := fun k => flip_valid true (x.valid k) }
  have h : Function.Involutive reverse := by
    intro x
    exact Cell.ext (Prod.ext rfl (Bool.not_not _)) fun k =>
      flip_involutive true (D x.tile k).val (x.coord k)
  exact ⟨reverse, reverse, h, h⟩

theorem mirror_tile (x : X) : (mirror W H keep x).tile = (x.tile.1, !x.tile.2) := rfl

theorem mirror_side (x : X) : (mirror W H keep x).tile.2 = !x.tile.2 := rfl

theorem mirror_coord (x : X) (k : Fin 2) :
    (mirror W H keep x).coord k = ((D x.tile k).val : ℤ) - 1 - x.coord k := rfl

theorem mirror_involutive : Function.Involutive (mirror W H keep) :=
  (mirror W H keep).left_inv

/-- A step to the other sheet is the reflected copy of its starting cell. -/
theorem step_switch (j : Fin 2) (x : X) (h : ((G).step j x).tile.2 ≠ x.tile.2) :
    (G).step j x = mirror W H keep x := by
  by_cases hj : x.coord j + 1 < (D x.tile j).val
  · exact (h (congrArg Prod.snd ((G).step_inner hj).1)).elim
  rw [(G).step_outer (le_of_not_gt hj)] at h ⊢
  by_cases hn : target j true x.tile.2 x.tile.1.val ∈ keep
  · apply (h ?_).elim
    change (advance keep j true x.tile).2 = x.tile.2
    rw [advance, dite_eq_left hn]
  refine Cell.ext ?_ fun k => ?_
  · change advance keep j true x.tile = (x.tile.1, !x.tile.2)
    rw [advance, dite_eq_right hn]
  rw [mirror_coord]
  change (if k = j then 0 else flip (reflect keep j x.tile) (D x.tile k).val (x.coord k)) = _
  by_cases hk : k = j
  · subst k
    rw [ite_eq_left rfl]
    have hx := (x.valid j).2
    omega
  · simp only [ite_eq_right hk, reflect, ite_eq_right hn]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
