module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Tariff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The separated tuple price times the terminal clock has a common
volume denominator. Summing the last endpoint removes its final power. -/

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

open Long.Cone.Calm (legCoef ringCoef padCoef freeCount tupleFactor ringFloor bareCoef
  rate bedRate)
open Length.Ratio.Window (width_pos density_pos)
open Qualification (amplitude)
open Threshold (axial boxDensity)
open NearLeg (width)
variable {A B C C' : ℝ}

def fraction (v n : ℕ) := (n:ℝ) / ((2:ℝ)^v)^3

def shape (m v t s n : ℕ) :=
  ((2:ℝ)^s)^(3*(m+2)) * ((2:ℝ)^t)^24 * (fraction v n ^ (m+1) + fraction v n ^ m)

theorem shape_nonneg (m v t s n : ℕ) : 0 ≤ shape m v t s n := by
  unfold shape fraction
  positivity

def factor (m : ℕ) (A B C C' : ℝ) :=
  27 * B * ((4*1)^(m+2) * (C * (4608*A)^(m+1) * (C*A^2 + 4608*A + A^2))) *
    (((m:ℝ)+2)^2 * (4 + (16*C' + 864*A + 256)/C * A^2))

theorem factor_nonneg (m : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C) (hC' : 0 ≤ C') :
    0 ≤ factor m A B C C' := by
  unfold factor
  positivity

def entries (v N j t : ℕ) (L R P : ℝ) :=
  (∑ b : ↥(box N), ends v b * ENNReal.ofReal 1) *
    (ENNReal.ofReal L * load (Clock.graph τ N) (ends v) [sample τ v N] (ends v) 1 +
      54 * ENNReal.ofReal R * tagged (N := N) τ v (cellMax (corner v) (j+2) (t-2)) +
      4 * ENNReal.ofReal P * tagged τ v (ballClock 1 (disk v N)))

theorem entries_le (h : Funds τ v N m B) (hjt : j+t = v) (ht : 2 ≤ t)
    {L R P : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hP : 0 ≤ P) :
    entries τ v N j t L R P ≤ ENNReal.ofReal (27*(((2:ℝ)^t)^12*((2:ℝ)^v)^3)*
      (B * (L + 54*R*clock ν v + 4*P*clock ν v))) * capital τ v := by
  have hb := Clock.clock_pos τ v
  have hB := h.positive
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 27*(((2:ℝ)^t)^12*((2:ℝ)^v)^3)),mul_assoc]
  refine mul_le_mul' (ends_upper v N t) ?_
  rw [show B * (L + 54*R*clock ν v + 4*P*clock ν v) =
    L*B + 54*R*(B*clock ν v) + 4*P*(B*clock ν v) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    add_mul,add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [ENNReal.ofReal_mul hL,mul_assoc]
    exact mul_le_mul' le_rfl h.one
  · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 54*R),ENNReal.ofReal_mul (by norm_num),
      show ENNReal.ofReal 54 = 54 by norm_num,mul_assoc (54 * ENNReal.ofReal R)]
    exact mul_le_mul' le_rfl (h.cell (j+2) (t-2) (by omega))
  · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4*P),ENNReal.ofReal_mul (by norm_num),
      show ENNReal.ofReal 4 = 4 by norm_num,mul_assoc (4 * ENNReal.ofReal P)]
    exact mul_le_mul' le_rfl h.ball

def fees (v N m j t s n : ℕ) (C C' : ℝ) :=
  entries τ v N j t
    (legCoef ν (3/2) C C' (1/clock ν v) (ringFloor ν j) m n (2^(j+t-s)) j)
    (ringCoef ν (3/2) C (1/clock ν v) (ringFloor ν j) m n (2^(j+t-s)) j)
    (padCoef ν (3/2) C (1/clock ν v) m n (2^(j+t-s)) j)

theorem fees_le (h : Funds τ v N m B) (hr : Adaptive.Record ν (3/2) A v)
    (hC : 0 < C) (hC' : 0 ≤ C') (hjt : j+t = v) (ht : 4 ≤ t) (hs : s+2 ≤ t) (hn : 1 ≤ n) :
    fees τ v N m j t s n C C' ≤
      ENNReal.ofReal (factor m A B C C' * shape m v t s n) * capital τ v := by
  have hv := Length.Return.Active.band τ
  have hB := h.positive
  have hA := zero_lt_one.trans_le hr.one
  have he := Clock.clock_pos τ v
  have hω : 0 ≤ 1 / clock ν v := by positivity
  have h₀ := Tariff.factor_nonneg (ρ := 3/2) (m := m) (j := j) hv hC hω (2^(j+t-s))
  have h₁ := Tariff.factor_le (m := m) hr hv (by norm_num) hC zero_le_one hjt hs
  have h₂ := Tariff.tariff (m := m) hr hv hC hC' hω hjt ht hn (2^(j+t-s))
  have hp := Layer.padUnit_pos τ (3/2) j hC
  have hf : 0 ≤ freeCount m n := by unfold freeCount; positivity
  have hR := Tariff.ringFloor_pos hv j
  have hg := hv.axial_pos (2^j)
  have hw := width_pos hv (3/2) j
  have hd := density_pos hv (D := 2^j) (by positivity)
  unfold fees
  refine (entries_le τ h hjt (by omega) (mul_nonneg h₀ (by positivity))
    (mul_nonneg h₀ (by positivity)) (mul_nonneg h₀ (by positivity))).trans ?_
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  set T₁ := (4*1:ℝ)^(m+2) * (C * (4608*A)^(m+1) * (C*A^2 + 4608*A + A^2))
  set T₂ := ((m:ℝ)+2)^2 * (4 + (16*C' + 864*A + 256)/C * A^2)
  set Y := ((2:ℝ)^s)^(3*(m+2))
  set X := (2:ℝ)^t
  set M := ((2:ℝ)^v)^3
  have hM : 0 < M := by positivity
  calc _ ≤ 27*(X^12*M)*(B * (T₁*Y*X^6 / M^(m+2) * T₂ * X^6 *
        ((n:ℝ)^(m+1) + (n:ℝ)^m*M))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hB.le
        exact h₂.trans (by gcongr; exact h₁)
    _ = _ := by
      change _ = 27*B*T₁*T₂ * (Y * X^24 * (((n:ℝ)/M)^(m+1)+((n:ℝ)/M)^m))
      simp only [div_pow]
      field_simp
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
