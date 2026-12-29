module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Unit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The extra mark costs one clock divided by its mean scale.
All remaining estimates are moments of an unmarked full path. -/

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
local notation "G" => Clock.graph τ N

open Marks (measurable_lag)

def tagged (v : ℕ) (X : Reading ↥(box N)) :=
  final G (ends v) [sample τ v N] (ends v) X 1

def repetition (v N : ℕ) : Reading ↥(box N) :=
  fun s => lag (sample τ v N) 1 s * lag (sample τ v N) 1 s

def countCost (m : ℕ) : ℝ := ((((m+1:ℕ):ℝ)+1)^2 + (((m+1:ℕ):ℝ)+1))*27

theorem countCost_pos (m : ℕ) : 0 < countCost m := by unfold countCost; positivity

/-- The clocks needed at a single radius. -/
structure Funds (v N m : ℕ) (B : ℝ) : Prop where
  positive : 0 < B
  one : load (Clock.graph τ N) (ends v) [sample τ v N] (ends v) 1 ≤
    ENNReal.ofReal B * capital τ v
  third : tagged τ v (repetition τ v N) ≤ ENNReal.ofReal B * capital τ v
  second : final (Clock.graph τ N) (ends v) [] (ends v) (repetition τ v N) 1 ≤
    ENNReal.ofReal B * capital τ v
  ball : tagged τ v (ballClock 1 (disk v N)) ≤ ENNReal.ofReal (B * clock ν v) * capital τ v
  cell : ∀ i n : ℕ, i+n = v → tagged (N := N) τ v (cellMax (corner v) i n) ≤
    ENNReal.ofReal (B * clock ν v) * capital τ v
  close : ∀ i n : ℕ, i+n = v →
    tagged τ v (crossing 1 (disk v N) (corner v) i n m) ≤
      ENNReal.ofReal (B * clock ν v^(m+2) * ((2:ℝ)^n)^(-(1/2:ℝ))) * capital τ v

variable {B A : ℝ}

theorem disk_time {p : ℕ} (h : Delay.whole τ v N
    (fun s => (ENNReal.ofReal (Marked.stay (disk v N) s))^p) ≤ ENNReal.ofReal A) :
    final G (ends v) [] (ends v) (fun s => ballClock 1 (disk v N) s ^ p) 1 ≤
      ENNReal.ofReal A * capital τ v := by
  refine le_trans ?_ ((whole_iff τ v N).mpr h)
  exact final_mono _ zero_le_one fun s _ hs => le_of_eq (by rw [disk_clock v hs])

theorem mix_time {p : ℕ} (h : Delay.whole τ v N
    (fun s => cellMax (corner v) i n s * (ENNReal.ofReal (Marked.stay (disk v N) s))^p) ≤
      ENNReal.ofReal A) :
    final G (ends v) [] (ends v)
      (fun s => cellMax (corner v) i n s * ballClock 1 (disk v N) s ^ p) 1 ≤
      ENNReal.ofReal A * capital τ v := by
  refine le_trans ?_ ((whole_iff τ v N).mpr h)
  exact final_mono _ zero_le_one fun s _ hs => le_of_eq (by rw [disk_clock v hs])

theorem price_one (h : final G (ends v) [] (ends v)
    (fun s => ballClock 1 (disk v N) s ^ 1) 1 ≤ ENNReal.ofReal (B * clock ν v ^ 1) * capital τ v) :
    load G (ends v) [sample τ v N] (ends v) 1 ≤ ENNReal.ofReal B * capital τ v := by
  rw [← final_one _ zero_le_one]
  have hu := Clock.clock_pos τ v
  have hh := order_bound τ v N (X := fun _ => 1) measurable_const
  simp only [mul_one] at hh
  simp only [pow_one] at h
  refine (hh.trans (mul_le_mul' le_rfl h)).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),show 1/clock ν v * (B * clock ν v) = B by
    field_simp]

theorem price_ball (h : final G (ends v) [] (ends v)
    (fun s => ballClock 1 (disk v N) s ^ 2) 1 ≤ ENNReal.ofReal (B * clock ν v ^ 2) * capital τ v) :
    tagged τ v (ballClock 1 (disk v N)) ≤ ENNReal.ofReal (B * clock ν v) * capital τ v := by
  have hu := Clock.clock_pos τ v
  have hh := order_bound τ v N (measurable_ballClock 1 (disk v N))
  simp only [← sq] at hh
  refine (hh.trans (mul_le_mul' le_rfl h)).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    show 1/clock ν v * (B * clock ν v ^ 2) = B * clock ν v by field_simp]

theorem price_axis (h : final G (ends v) [] (ends v)
    (fun s => cellMax (corner v) i n s * ballClock 1 (disk v N) s ^ 1) 1 ≤
      ENNReal.ofReal (B * clock ν v ^ 2) * capital τ v) :
    tagged (N := N) τ v (cellMax (corner v) i n) ≤
      ENNReal.ofReal (B * clock ν v) * capital τ v := by
  have hu := Clock.clock_pos τ v
  have hh := order_bound τ v N (measurable_cellMax (corner v) i n)
  simp only [pow_one,mul_comm (cellMax (corner v) i n _)] at h
  refine (hh.trans (mul_le_mul' le_rfl h)).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    show 1/clock ν v * (B * clock ν v ^ 2) = B * clock ν v by field_simp]

theorem repeat_moment (p : ℕ)
    (h : final G (ends v) [] (ends v)
      (fun s => ballClock 1 (disk v N) s ^ p) 1 ≤ ENNReal.ofReal (B * clock ν v ^ p) * capital τ v) :
    final G (ends v) [] (ends v) (fun s => lag (sample τ v N) 1 s ^ p) 1 ≤
      ENNReal.ofReal B * capital τ v := by
  have hu := Clock.clock_pos τ v
  have hm : Measurable fun s => ballClock 1 (disk v N) s ^ p :=
    (measurable_ballClock _ _).pow_const p
  simp only [sample_lag,mul_pow]
  rw [final_scale G hm]
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    show (1/clock ν v)^p * (B * clock ν v ^ p) = B by rw [div_pow,one_pow]; field_simp]

theorem price_third (h : final G (ends v) [] (ends v)
    (fun s => lag (sample τ v N) 1 s ^ 3) 1 ≤ ENNReal.ofReal B * capital τ v) :
    tagged τ v (repetition τ v N) ≤ ENNReal.ofReal B * capital τ v := by
  have hm : Measurable (repetition τ v N) :=
    (measurable_lag _ _).mul (measurable_lag _ _)
  refine (final_order G zero_le_one [sample τ v N] hm).trans ?_
  simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,repetition,← mul_assoc]
  simpa only [pow_succ,pow_zero,one_mul] using h

theorem price_cross (h : final G (ends v) [] (ends v)
    (fun s => cellMax (corner v) i n s * ballClock 1 (disk v N) s ^ (m+2)) 1 ≤
      ENNReal.ofReal (B * clock ν v ^ (m+3) * ((2:ℝ)^n)^(-(1/2:ℝ))) * capital τ v) :
    tagged τ v (crossing 1 (disk v N) (corner v) i n m) ≤
      ENNReal.ofReal (countCost m * B * clock ν v^(m+2) * ((2:ℝ)^n)^(-(1/2:ℝ))) * capital τ v := by
  have hu := Clock.clock_pos τ v
  have hc := countCost_pos m
  have hc' : ENNReal.ofReal (countCost m) =
      ((((m+1:ℕ):ℝ≥0∞)+1)^2 + (((m+1:ℕ):ℝ≥0∞)+1))*27 := by
    rw [countCost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_natCast,ENNReal.ofReal_one]
    norm_num
  have hh := order_bound τ v N (measurable_crossing 1 (disk v N) (corner v) i n m)
  refine hh.trans ?_
  have he : (fun s => ballClock 1 (disk v N) s * crossing 1 (disk v N) (corner v) i n m s) =
      (fun s => ENNReal.ofReal (countCost m) *
        (cellMax (corner v) i n s * ballClock 1 (disk v N) s ^ (m+2))) := by
    funext s
    rw [hc',crossing,ballClock,pow_succ _ (m+1)]
    ring
  have hm : Measurable fun s => cellMax (corner v) i n s * ballClock 1 (disk v N) s ^ (m+2) :=
    (measurable_cellMax _ _ _).mul ((measurable_ballClock _ _).pow_const _)
  rw [he,final_scale G hm]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [pow_succ _ (m+2)]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
