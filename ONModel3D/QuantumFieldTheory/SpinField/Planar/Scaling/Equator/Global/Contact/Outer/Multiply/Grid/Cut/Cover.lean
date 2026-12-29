module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Cut
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! A cover of a nonempty region selects at least two grid cells. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid

open Recovery.Plane.Footprint.Exterior.Grid (Cover tile tile_mem lower mem_inset)
open Recovery.Plane.Hole.Rectangle (coord_zero)
open Set

theorem two_le_card {D : Set ℂ} (g : Cover D) (hD : D.Nonempty) : 2 ≤ g.cells.card := by
  obtain ⟨z,hz⟩ := hD
  let r := 3*g.side/4
  have hr : 0 < r := by dsimp only [r]; linarith only [g.side_pos]
  have hrl : r < g.side := by dsimp only [r]; linarith only [g.side_pos]
  let a := z-(r:ℂ)
  let b := z+(r:ℂ)
  have ha : dist a z < g.side := by
    rw [dist_eq_norm,show a-z = -(r:ℂ) by dsimp [a]; abel,norm_neg,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact hrl
  have hb : dist b z < g.side := by
    rw [dist_eq_norm,show b-z = (r:ℂ) by dsimp [b]; abel,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact hrl
  let p := tile g.side a
  let q := tile g.side b
  have hp : p ∈ g.cells := (g.selected p).mpr
    ⟨a,tile_mem g.side_pos a,Metric.mem_thickening_iff.mpr ⟨z,hz,ha⟩⟩
  have hq : q ∈ g.cells := (g.selected q).mpr
    ⟨b,tile_mem g.side_pos b,Metric.mem_thickening_iff.mpr ⟨z,hz,hb⟩⟩
  have hne : p ≠ q := by
    intro he
    have hlo := (mem_inset.mp (tile_mem g.side_pos a) 0).1
    have hhi := (mem_inset.mp (tile_mem g.side_pos b) 0).2
    change lower g.side p 0+0 ≤ a.re at hlo
    change b.re ≤ lower g.side q 0+g.side-0 at hhi
    rw [← he] at hhi
    simp only [a,b,Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hlo hhi
    dsimp only [r] at hlo hhi
    linarith only [hlo,hhi,g.side_pos]
  exact Finset.one_lt_card.mpr ⟨p,hp,q,hq,hne⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid
end
