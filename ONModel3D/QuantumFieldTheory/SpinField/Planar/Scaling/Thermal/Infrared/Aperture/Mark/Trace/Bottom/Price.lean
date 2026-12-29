module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Tariff.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Bed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The terminal response is bounded by one. The local price uses
the two-power shift from quartering the separation radius. -/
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

open Long.Cone.Calm (onSet cellMax crossing ballClock measurable_crossing measurable_cellMax
  measurable_ballClock crowd crowd_le measurable_crowd quota)
open Current.Twist.Row.Aperture.Chosen renaming volume → content
variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open Long.Cone.Calm (bareCoef bedRate)
open Qualification (amplitude)
open Length.Return (Active)
open Threshold (axial)
open Adaptive
variable {A B C ε c : ℝ}


namespace Bottom

def price (m : ℕ) (A B C : ℝ) := 27 * B * C * (4608*A)^(m+1) * ((m:ℝ)+2)

def amount (v m s n : ℕ) :=
  ((2:ℝ)^s)^(3*(m+2)) * ((2:ℝ)^v)^12 *
    (amplitude ν (2^v))⁻¹ * ((n:ℝ)/((2:ℝ)^v)^3)^(m+1)

theorem amount_nonneg (v m s n : ℕ) : 0 ≤ amount τ v m s n := by
  have hb := (Active.band τ).amplitude_pos (2^v)
  unfold amount
  positivity

theorem price_nonneg (hA : 1 ≤ A) (hB : 0 < B) (hC : 0 < C) (m : ℕ) :
    0 ≤ price m A B C := by
  have ha := zero_lt_one.trans_le hA
  unfold price
  positivity

private theorem quarter (hr : Adaptive.Record ν (3/2) A v) (hs : s+2 ≤ v) :
    72 * amplitude ν (2^(v-s)/4) ≤ 4608*A*((2:ℝ)^s)^3 * amplitude ν (2^v) := by
  have hl : (2:ℕ)^(v-s)/4 = 2^(v-s-2) := by
    rw [show v-s = (v-s-2)+2 by omega,pow_add]
    simp
  have hh := (amplitude_width (ρ := 3/2) (v-s-2)).trans
    (Tariff.width_cube hr (Active.band τ) (by norm_num) (t := s+2) (by omega))
  rw [hl]
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 72)).trans_eq ?_
  rw [pow_add]
  ring

theorem real_price (hr : Adaptive.Record ν (3/2) A v) (hs : s+2 ≤ v)
    (hC : 0 < C) (hB : 0 < B) (m n : ℕ) :
    27*(((2:ℝ)^v)^12*((2:ℝ)^v)^3) *
      (bareCoef ν C (1/clock ν v) m n (2^(v-s)) * B) ≤
      price m A B C * amount τ v m s n := by
  let b := amplitude ν (2^v)
  let Y := ((2:ℝ)^s)^(3*(m+2))
  have hb : 0 < b := (Active.band τ).amplitude_pos _
  have ha := zero_lt_one.trans_le hr.one
  have hw : (72 * amplitude ν (2^(v-s)/4))^(m+1) ≤
      (4608*A)^(m+1) * Y * b^(m+1) := by
    refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (quarter τ hr hs) (m+1)).trans ?_
    rw [mul_pow,mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by omega)) (by positivity)) (by positivity)
  have hg : axial ν (2^(v-s)) ≤ 1 :=
    (le_abs_self _).trans (abs_spinTwoPoint_le_one ν _)
  have hg₀ := (Active.band τ).axial_nonneg (2^(v-s))
  have he := Clock.clock_pos τ v
  have hy : bareCoef ν C (1/clock ν v) m n (2^(v-s)) ≤
      (1/clock ν v)^(m+2) * (C * ((4608*A)^(m+1) * Y * b^(m+1)) * 1) *
        (((m:ℝ)+2)*(n:ℝ)^(m+1)) := by
    unfold bareCoef
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hw hC.le) hg hg₀ (by positivity)) (by positivity))
      (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy hB.le)
    (by positivity : 0 ≤ 27*(((2:ℝ)^v)^12*((2:ℝ)^v)^3))).trans_eq ?_
  change 27*(((2:ℝ)^v)^12*((2:ℝ)^v)^3) *
    ((1/(((2:ℝ)^v)^3*b))^(m+2) * (C * ((4608*A)^(m+1) * Y * b^(m+1)) * 1) *
      (((m:ℝ)+2)*(n:ℝ)^(m+1)) * B) =
      price m A B C * (Y * ((2:ℝ)^v)^12 * b⁻¹ * ((n:ℝ)/((2:ℝ)^v)^3)^(m+1))
  rw [price,div_pow,div_pow]
  field_simp
  ring

end Bottom

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
