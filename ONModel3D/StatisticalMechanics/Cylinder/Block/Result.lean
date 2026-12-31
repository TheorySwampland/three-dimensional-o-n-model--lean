module

public import ONModel3D.StatisticalMechanics.Cylinder.Block.Estimate
public import ONModel3D.StatisticalMechanics.Cylinder.Block.Window
import ONModel3D.StatisticalMechanics.Cylinder.Parts.Form
import Mathlib.Tactic

/-! The variance of the sum of the smoothed spin squares, simultaneously
for all fields in the shape window and all sufficiently large even widths. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block

open Filter
open Resistance (wide Estimate)

variable {N : ℕ+} {β ρ m δ : ℝ} {r : ℕ} [NeZero r]

theorem control (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m) (hd : δ < 1/2)
    (hr : Estimate N β r wide) (ht : Radial.TailOn N β r wide) :
    Shape.Block N β ρ m r δ := by
  obtain ⟨K,J,hK,hJ,he⟩ := data hρ hm hd hr ht
  refine ⟨bound N r β K J (Parts.form_cost β J),bound_pos N r β K hJ _,?_⟩
  filter_upwards [he,Shape.even] with L h hL t hT
  obtain ⟨hh,h₁,hR,hTail⟩ := h t hT
  obtain ⟨hn,hlo,hhi,hnL⟩ := side_bounds L
  have hs := side_le (by exact_mod_cast L.pos : 1 ≤ (L.val:ℝ)) hhi
  refine ⟨side L,hn,hlo,hhi,?_⟩
  exact estimate hN hβ hL hK hJ (Parts.form_cost_nonneg β J) hn hnL hs hh hR hTail
    (Parts.form_input (Torque.regular (Sign.period r L) hn) hβ.le h₁ hTail)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block
