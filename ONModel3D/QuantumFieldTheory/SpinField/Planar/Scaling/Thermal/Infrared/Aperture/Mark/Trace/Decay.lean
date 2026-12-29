module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Spill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The aggregate of a clock estimate and a count event is bounded
by the same negative power. Only one temperature enters the comparison. -/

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

open Long.Cone.Calm (quota_spec quota_power Tuned)
open Current.Twist.Row.Aperture.Chosen (extent extent_pos)
open Qualification (amplitude)
variable {A B C K E W R γ α κ : ℝ} {T : ℕ} (τ : Length.Band)
local notation "ν" => XY.freeState τ

theorem inverse (h : Adaptive.Record ν (3/2) A v) :
    (amplitude ν (2^v))⁻¹ ≤ (A / Power.floor) * ((2:ℝ)^v)^3 := by
  have ha := (Length.Return.Active.band τ).amplitude_pos (2^v)
  have hA := zero_lt_one.trans_le h.one
  have hf := Power.floor_pos
  have h₁ : Power.floor / A ≤ clock ν v :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)).trans (Power.lower τ h)
  rw [clock,div_le_iff₀ hA] at h₁
  rw [inv_le_iff_one_le_mul₀ ha,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hf,one_mul]
  exact h₁.trans_eq (by ring)

theorem combine {P : (↥(box N) → ℝ) → Set ↥(box N)}
    (hp : Funds τ v N m B) (hy : Thin τ V d v N γ C)
    (hc : Tuned (1/2) γ T m α κ) (hγ : γ ≤ 1) (hC : 0 < C)
    (hK : 0 < K) (hE : 0 < E) (hw : K * E + (B + extent V * C) ≤ W)
    (he : j+t = v) (ht : d+1 ≤ t)
    (hP : ∀ r, P r ⊆ tube V (j+d+1) v r)
    (hR : R ≤ E * ((2:ℝ)^t)^(-κ))
    (hbound : exposure τ v P ≤ ENNReal.ofReal (K * R) * capital τ v +
      ENNReal.ofReal (((2:ℝ)^t)^(γ/4)) * excess τ v (limit v t γ) P) :
    exposure τ v P ≤ ENNReal.ofReal (W * ((2:ℝ)^t)^(-κ)) * capital τ v := by
  have hB := hp.positive
  have hV := extent_pos V
  have hx := excess_le τ hp (show t ≤ v by omega) hγ hC (hy j t he ht) hP
  refine (hbound.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hR hK.le)) le_rfl) hx)).trans ?_
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),← mul_assoc]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hn : ((2:ℝ)^t)^(-(γ/4)) ≤ ((2:ℝ)^t)^(-κ) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (neg_le_neg hc.event)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (by positivity))).trans
    ((add_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hw (by positivity)))

theorem separation (ht : 2 ≤ T) {a b : ℕ} (hu : d+5 + T*(a+b) ≤ t) :
    d+1 ≤ t ∧ a ≤ t/T ∧ b ≤ t/T ∧ t/T+2 ≤ t := by
  have hi : a+b ≤ t/T := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hh : t/T ≤ t/2 := Nat.div_le_div_left ht (by norm_num)
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
