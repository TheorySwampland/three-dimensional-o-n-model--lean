module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock.Chain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed enlargement changes the endpoint normalizer by a uniform
factor. The two clocks cost one dyadic volume factor each. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Long.Cone.Order
open Bridge.Chain.Marks (lag)
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Prediction (observedSites)
open Relative (block)
open scoped ENNReal Classical

variable {N v j t i s n d m : ℕ} {V : Annulus}

open Current.Twist.Row.Aperture.Chosen (depth mark weight box_room box_in)
variable (τ : Length.Band)
local notation "ν" => XY.freeState τ

namespace Convert

def panelRate (d : ℕ) : ℝ := ((2 * (2:ℝ)^d + 1)^3)^2

theorem panelRate_pos (d : ℕ) : 0 < panelRate d := by unfold panelRate; positivity

private theorem window_card (j d : ℕ) : ((Contact.window (j+d)).card:ℝ) ≤
    panelRate d * ((Contact.window j).card:ℝ) := by
  have he := Contact.cube_upper (2^d) (t := 2^j) (one_le_pow₀ one_le_two)
  rw [← pow_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,add_comm d j] at he
  have hh : ((2:ℝ)^j)^3 ≤ (box (2^j)).card := by exact_mod_cast Contact.cube_lower (2^j)
  have hl := he.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [Contact.window,Contact.window,Finset.card_product,Finset.card_product,Nat.cast_mul,
    Nat.cast_mul,← sq,← sq,panelRate,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hl _

theorem unit_le (j d : ℕ) :
    Contact.unit ν j ≤ panelRate d * Contact.unit ν (j+d) := by
  have hj := Mark.unit_pos τ j
  have hj' := Mark.unit_pos τ (j+d)
  rw [Contact.unit,inv_pos] at hj hj'
  rw [Contact.unit,Contact.unit,← one_div,← div_eq_mul_inv,div_le_div_iff₀ hj hj',one_mul]
  have ha := (Length.Return.Active.band τ).regular.axial_antitone
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right j d))
  rw [← mul_assoc]
  exact mul_le_mul (window_card j d) ha
    ((Length.Return.Active.band τ).axial_nonneg _) (by have := panelRate_pos d; positivity)

theorem clock_le (j d : ℕ) :
    clock ν (j+d) ≤ ((2:ℝ)^d)^3 * clock ν j := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    Clock.clock_ratio τ (i := j) (j := j+d) (t := 2^d) (by omega)
      (by rw [pow_add,mul_comm])

end Convert

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
