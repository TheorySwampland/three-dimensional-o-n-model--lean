module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Common
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Estimate
public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Result
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
import Mathlib.Tactic

/-! The resistance and conditional sign bounds give one constant for
the radial variance throughout the enlarged logarithmic window. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open Filter
open Sign (Space period)
open Cylinder.Resistance (wide Estimate)

variable {N : ℕ+} {β : ℝ} {r : ℕ} [NeZero r]

theorem control_of_window (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hr : Estimate N β r wide) (ht : TailOn N β r wide) :
    ControlOn N β r wide := by
  obtain ⟨C,K,J,hC,hK,hJ,he⟩ := common hr ht
  let B := max (8 * (49 * J)) (Parts.cost β J)
  let W := priceBound N r β K B
  have hB : 0 ≤ B := (Parts.cost_nonneg β J).trans (le_max_right ..)
  have hW : 0 < W + 1 := add_pos_of_nonneg_of_pos (priceBound_nonneg N r β K hB) one_pos
  refine ⟨C,Real.sqrt (W + 1),hC,Real.sqrt_pos.mpr hW,?_⟩
  filter_upwards [he,Shape.even] with L h hL H hH
  obtain ⟨h₁,hh,hR,hT⟩ := h H hH
  let a := H / Fintype.card (Space r L)
  have hx := estimate hN hβ hL h₁ hK hJ hR hT
    (Conditional.f β (period r L) a) (Parts.input hβ.le hh hT)
  rw [div_pow,Real.sq_sqrt hW.le]
  exact hx.trans (div_le_div_of_nonneg_right (lt_add_one W).le (sq_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
