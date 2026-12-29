module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Add the three clock estimates and the large count event. The
same comparison handles a protected shell and the innermost strip. -/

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

variable {B Q ε c Y : ℝ} {P : (↥(box N) → ℝ) → Set ↥(box N)}

def bill (m v N s d : ℕ) (ε c : ℝ) (Z X : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ε * load (Clock.graph τ N) (ends v) [sample τ v N] (ends v) 1 +
    ENNReal.ofReal (ε^(m+1))⁻¹ * (Z + ENNReal.ofReal ((1 / clock ν v)^(m+2)) *
      tagged τ v (crossing 1 (disk v N) (corner v) (v-(s-d)) (s-d) m)) +
    (ENNReal.ofReal c * X + (ENNReal.ofReal c)⁻¹ * tagged τ v (repetition τ v N))

def size (B Q : ℝ) (d : ℕ) := B + Q + B * ((2:ℝ)^d)^(1/2:ℝ)

theorem size_pos (hB : 0 < B) (hQ : 0 ≤ Q) (d : ℕ) : 0 < size B Q d := by
  unfold size
  positivity

theorem bill_le (h : Funds τ v N m B) (he : 0 < ε) (hc : 0 < c) (hQ : 0 ≤ Q) (hY : 0 ≤ Y)
    (hds : d ≤ s) (hs : s ≤ v) {Z : ℝ≥0∞}
    (hZ : Z ≤ ENNReal.ofReal (Q * Y) * capital τ v) (X : ℝ≥0∞) :
    bill τ m v N s d ε c Z X ≤
      ENNReal.ofReal (size B Q d * (ε + (ε^(m+1))⁻¹ * (Y + ((2:ℝ)^s)^(-(1/2:ℝ))) + c⁻¹)) *
        capital τ v + ENNReal.ofReal c * X := by
  have hb := Clock.clock_pos τ v
  have hB := h.positive
  let E := B * ((2:ℝ)^d)^(1/2:ℝ)
  have hE : 0 ≤ E := by unfold E; positivity
  let D := ((2:ℝ)^s)^(-(1/2:ℝ))
  have hD : 0 ≤ D := by unfold D; positivity
  have h₁ : ENNReal.ofReal ε * load G (ends v) [sample τ v N] (ends v) 1 ≤
      ENNReal.ofReal (B*ε) * capital τ v := by
    rw [mul_comm B,ENNReal.ofReal_mul he.le,mul_assoc]
    exact mul_le_mul' le_rfl h.one
  have h₂ : ENNReal.ofReal ((1/clock ν v)^(m+2)) *
      tagged τ v (crossing 1 (disk v N) (corner v) (v-(s-d)) (s-d) m) ≤
      ENNReal.ofReal (E * D) * capital τ v := by
    have hd : ((2:ℝ)^(s-d))^(-(1/2:ℝ)) = ((2:ℝ)^d)^(1/2:ℝ) * D := by
      have ee : (2:ℝ)^s = 2^(s-d) * 2^d := by rw [← pow_add,Nat.sub_add_cancel hds]
      unfold D
      rw [ee,Real.mul_rpow (by positivity) (by positivity),mul_left_comm,
        ← Real.rpow_add (by positivity),add_neg_cancel,Real.rpow_zero,mul_one]
    refine (mul_le_mul' le_rfl (h.close (v-(s-d)) (s-d) (by omega))).trans_eq ?_
    rw [hd,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [div_pow,one_pow]
    unfold E
    field_simp
  have h₃ : (ENNReal.ofReal c)⁻¹ * tagged τ v (repetition τ v N) ≤
      ENNReal.ofReal (B*c⁻¹) * capital τ v := by
    rw [mul_comm B,ENNReal.ofReal_mul (by positivity),mul_assoc,ENNReal.ofReal_inv_of_pos hc]
    exact mul_le_mul' le_rfl h.third
  have hz : 0 ≤ (ε^(m+1))⁻¹ := by positivity
  unfold bill
  refine (add_le_add (add_le_add h₁ (mul_le_mul' le_rfl (add_le_add hZ h₂)))
    (add_le_add le_rfl h₃)).trans ?_
  rw [← add_mul,← mul_assoc,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hz,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    add_comm (ENNReal.ofReal c * _),← add_assoc,← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
  change _ ≤ (B+Q+E) * (ε + (ε^(m+1))⁻¹ * (Y + D) + c⁻¹)
  have w₁ : 0 ≤ (Q+E)*ε := by positivity
  have w₂ : 0 ≤ (B+E)*((ε^(m+1))⁻¹*Y) := by positivity
  have w₃ : 0 ≤ (B+Q)*((ε^(m+1))⁻¹*D) := by positivity
  have w₄ : 0 ≤ (Q+E)*c⁻¹ := by positivity
  linarith only [w₁,w₂,w₃,w₄]

theorem ends_upper (v N t : ℕ) :
    (∑ b : ↥(box N), ends v b * ENNReal.ofReal 1) ≤
      ENNReal.ofReal (27*(((2:ℝ)^t)^12*((2:ℝ)^v)^3)) := by
  rw [ends,Current.Twist.Row.Aperture.Chosen.sum_weight,ENNReal.ofReal_one,Finset.sum_const,
    nsmul_eq_mul,mul_one,← ENNReal.ofReal_natCast]
  have hD : (observedSites (box N) (box (2^v))).card ≤ (box (2^v)).card :=
    Finset.card_le_card_of_injOn Subtype.val (fun _ h => (Prediction.mem_observedSites ..).mp h)
      (fun _ _ _ _ hh => Subtype.ext hh)
  have hc : ((box (2^v)).card : ℝ) ≤ 27 * ((2:ℝ)^v)^3 := by
    have hc := Contact.cube_upper 1 (t := 2^v) (one_le_pow₀ one_le_two)
    norm_num at hc
    exact hc
  have hh : (1:ℝ) ≤ ((2:ℝ)^t)^12 := one_le_pow₀ (one_le_pow₀ one_le_two)
  refine ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr hD).trans (hc.trans ?_))
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hh) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
