module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Double
import Mathlib.Tactic.FinCases

/-! Coordinates of the open angular indices along the pillow boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Port

open Pressure.Thermal (Cell)
open Pressure.Thermal.Pillow (Tile shape gluing advance target)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N))

local notation "D" => shape W H keep
local notation "X" => Cell D

/-- A crossing requires the last coordinate and an omitted neighboring tile. -/
theorem cut_iff (j : Fin 2) (x : X) :
    (surface W H keep).side ((surface W H keep).step j x) ≠ (surface W H keep).side x ↔
      x.coord j + 1 = (D x.tile j).val ∧ target j true x.tile.2 x.tile.1.val ∉ keep := by
  let s := gluing W H keep
  change (s.step j x).tile.2 ≠ x.tile.2 ↔ _
  by_cases hj : x.coord j + 1 < (D x.tile j).val
  · rw [(s.step_inner hj).1]
    exact ⟨fun h => (h rfl).elim, fun h => (ne_of_lt hj h.1).elim⟩
  have hout := le_of_not_gt hj
  have hlast : x.coord j + 1 = (D x.tile j).val := by
    have hx := (x.valid j).2
    omega
  rw [s.step_outer hout, hlast]
  change (advance keep j true x.tile).2 ≠ x.tile.2 ↔ _
  by_cases hn : target j true x.tile.2 x.tile.1.val ∈ keep
  · rw [advance, dite_eq_left hn]
    simp [hn]
  · rw [advance, dite_eq_right hn]
    change (!x.tile.2) ≠ x.tile.2 ↔ _
    simp only [hn, not_false_eq_true, and_self]
    cases x.tile.2 <;> decide

/-- A sheet of a retained tile whose positive coordinate step crosses the y cut. -/
abbrev Boundary := {p : ↥keep × Bool // target 1 true p.2 p.1.val ∉ keep}

/-- The open y indices are last-row cells indexed by the transverse coordinate. -/
def boundary : (Σ p : Boundary keep, Fin (D p.val 0).val) ≃ (surface W H keep).Cut 1 where
  toFun q := by
    let x : X :=
      { tile := q.1.val
        coord := ![(q.2.val : ℤ), ((D q.1.val 1).val : ℤ) - 1]
        valid := fun k => by
          fin_cases k
          · exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr q.2.isLt⟩
          have h : (0 : ℤ) < ((D q.1.val 1).val : ℤ) :=
            Int.ofNat_lt.mpr (D q.1.val 1).property
          change 0 ≤ ((D q.1.val 1).val : ℤ) - 1 ∧
            ((D q.1.val 1).val : ℤ) - 1 < (D q.1.val 1).val
          omega }
    refine ⟨x, (cut_iff W H keep 1 x).mpr ⟨?_, q.1.property⟩⟩
    change ((D q.1.val 1).val : ℤ) - 1 + 1 = (D q.1.val 1).val
    omega
  invFun x :=
    ⟨⟨x.val.tile, ((cut_iff W H keep 1 x.val).mp x.property).2⟩,
      ⟨(x.val.coord 0).toNat, Int.ofNat_lt.mp (by
        rw [Int.toNat_of_nonneg (x.val.valid 0).1]
        exact (x.val.valid 0).2)⟩⟩
  left_inv := by
    rintro ⟨p, i⟩
    rfl
  right_inv x := by
    apply Subtype.ext
    refine Cell.ext rfl fun k => ?_
    fin_cases k
    · exact Int.toNat_of_nonneg (x.val.valid 0).1
    have h := ((cut_iff W H keep 1 x.val).mp x.property).1
    change ((D x.val.tile 1).val : ℤ) - 1 = x.val.coord 1
    omega

theorem boundary_tile (p : Boundary keep) (i : Fin (D p.val 0).val) :
    (boundary W H keep ⟨p, i⟩).val.tile = p.val := rfl

theorem boundary_coord_zero (p : Boundary keep) (i : Fin (D p.val 0).val) :
    (boundary W H keep ⟨p, i⟩).val.coord 0 = i.val := rfl

theorem boundary_coord_one (p : Boundary keep) (i : Fin (D p.val 0).val) :
    (boundary W H keep ⟨p, i⟩).val.coord 1 = ((D p.val 1).val : ℤ) - 1 := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Port
end
