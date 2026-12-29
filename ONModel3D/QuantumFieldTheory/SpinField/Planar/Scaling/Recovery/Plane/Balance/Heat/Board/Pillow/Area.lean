module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow.Bound
import Mathlib.Tactic.Ring

/-! The real-valued areas removed by halving a width of the pillow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal (Cell)
open Pressure.Thermal.Pillow (shape four alternate card_inside card_total)

def innerArea (d a b c : ℕ+) : ℝ :=
  Fintype.card (Cell (shape (alternate d a) (alternate b c) four))

def outerArea (d a b c : ℕ+) : ℝ :=
  Fintype.card (Cell (shape (alternate d a) (alternate b c) fourᶜ))

private theorem doubled (d : ℕ+) : ((2 * d : ℕ+).val : ℝ) = 2 * (d.val : ℝ) := by
  change ((2 * d.val : ℕ) : ℝ) = _
  push_cast
  rfl

private theorem joined (d a : ℕ+) :
    ((2 * d + 2 * a : ℕ+).val : ℝ) = 2 * (d.val : ℝ) + 2 * (a.val : ℝ) := by
  change ((2 * d.val + 2 * a.val : ℕ) : ℝ) = _
  push_cast
  rfl

private theorem inner_formula (d a b c : ℕ+) :
    innerArea d a b c = 8 * (d.val : ℝ) * (b.val : ℝ) := by
  unfold innerArea
  exact_mod_cast card_inside d a b c

private theorem outer_formula (d a b c : ℕ+) :
    outerArea d a b c =
      2 * (2 * (d.val : ℝ) + 2 * (a.val : ℝ)) * (2 * (b.val : ℝ) + 2 * (c.val : ℝ)) -
        8 * (d.val : ℝ) * (b.val : ℝ) := by
  have h := card_total d a b c
  change innerArea d a b c + outerArea d a b c =
    (2 : ℝ) * (2 * d + 2 * a : ℕ+).val * (2 * b + 2 * c : ℕ+).val at h
  rw [inner_formula, joined, joined, add_comm] at h
  exact eq_sub_of_add_eq h

theorem inner_cut (d a b c v : ℕ+) (hb : b.val = 2 * v.val) :
    innerArea d a b c = innerArea d a v c + (4 : ℝ) * (2 * d : ℕ+).val * (v.val : ℝ) := by
  have he : (b.val : ℝ) = 2 * (v.val : ℝ) := by exact_mod_cast hb
  rw [inner_formula, inner_formula, doubled, he]
  ring

theorem band_cut (d a b c v : ℕ+) (hb : b.val = 2 * v.val) :
    outerArea d a b c = outerArea d a v c + (4 : ℝ) * (2 * a : ℕ+).val * (v.val : ℝ) := by
  have he : (b.val : ℝ) = 2 * (v.val : ℝ) := by exact_mod_cast hb
  rw [outer_formula, outer_formula, doubled, he]
  ring

theorem gap_cut (d a b c v : ℕ+) (hc : c.val = 2 * v.val) :
    outerArea d a b c =
      outerArea d a b v + (4 : ℝ) * (2 * d + 2 * a : ℕ+).val * (v.val : ℝ) := by
  have he : (c.val : ℝ) = 2 * (v.val : ℝ) := by exact_mod_cast hc
  rw [outer_formula, outer_formula, joined, he]
  ring

theorem column_cut (d a b c v : ℕ+) (ha : a.val = 2 * v.val) :
    outerArea d a b c =
      outerArea d v b c + (4 : ℝ) * (2 * b + 2 * c : ℕ+).val * (v.val : ℝ) := by
  have he : (a.val : ℝ) = 2 * (v.val : ℝ) := by exact_mod_cast ha
  rw [outer_formula, outer_formula, joined, he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
