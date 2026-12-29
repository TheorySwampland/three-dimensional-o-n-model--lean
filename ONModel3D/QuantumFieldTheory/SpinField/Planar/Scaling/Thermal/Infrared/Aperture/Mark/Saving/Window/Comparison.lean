module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Center
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both row normalizations use the same temperature and the same
top dyadic radius. The sliding estimate only needs the density there. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Window

open NonGaussian Threshold StatisticalMechanics.PhaseDiagram Scaling.Record
open Thermal.Length
open Critical (slidingConstant slidingConstant_pos)

variable (h : Bounds)

include h in
theorem density :
    ∃ C ≥ (1:ℝ), ∀ τ : Length.Band, ∀ j : ℕ, (2:ℝ)^j * m τ ≤ 1 →
      boxSum (XY.freeState τ) (2*2^j) ≤
        C * ((box (2^j)).card:ℝ) * axial (XY.freeState τ) (2^j) := by
  refine ⟨max 1 (4*slidingConstant*h.D),le_max_left ..,fun τ j hj => ?_⟩
  have hr := (h.record τ j hj).density j 0 (Nat.add_zero _)
  rw [pow_zero,one_pow,mul_one] at hr
  have hd := (Arrival.row_size (in_band τ.property)
    (one_le_pow₀ one_le_two : 1 ≤ (2:ℕ)^j) le_rfl).trans (mul_le_mul_of_nonneg_left hr
      (mul_pos (by norm_num) slidingConstant_pos).le)
  have hc : 0 < ((box (2^j)).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  refine ((div_le_iff₀ hc).mp hd).trans ?_
  rw [← mul_assoc,mul_right_comm (4*slidingConstant*h.D)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right ..) hc.le) ((Length.Return.Active.band τ).axial_nonneg _)

include h in
theorem past (d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ τ : Length.Band, ∀ j ≥ d, (2:ℝ)^j * m τ ≤ 1 →
      axial (XY.freeState τ) (2^(j-d)) ≤ C * axial (XY.freeState τ) (2^j) := by
  refine ⟨max 1 (h.D^2 * ((2:ℝ)^d)^3),le_max_left ..,fun τ j hj hv => ?_⟩
  exact ((h.record τ j hv).axial_top (Nat.sub_add_cancel hj)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) ((Length.Return.Active.band τ).axial_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Window
