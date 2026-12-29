module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.History
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The dyadic width gives a quadratic upper cost on every smaller
scale. It also gives a uniform linear lower bound on the full clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Bridge Bridge.Arm Bridge.Chain
open StatisticalMechanics.PhaseDiagram MeasureTheory
open Threshold (axial)
open Qualification (amplitude)
open Relative.Weak (Spaced)
open Dipole.Label (Far)
open scoped ENNReal Classical

variable {N D m l r v i j n k : ℕ} {B : Finset Site} {o : Site}
    {C : ℝ} (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N


open Length (g)
open Record.Contact (clock)

variable {A : ℝ}


theorem quadratic (h : Adaptive.Record ν (3/2) A v)
    (hv : i ≤ v) :
    leg τ i ≤ A * (((2:ℝ)^v / 2^i)^2) * leg τ v := by
  have he := (Adaptive.amplitude_width (ρ := 3/2) i).trans
    (h.width i (v-i) (Nat.add_sub_of_le hv))
  refine he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans h.one)) (Real.sqrt_nonneg _))
  rw [← Real.rpow_natCast ((2:ℝ)^v / 2^i) 2,div_eq_mul_inv ((2:ℝ)^v) ((2:ℝ)^i),← pow_sub₀ 2 two_ne_zero hv]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by norm_num)

theorem cubic (h : Adaptive.Record ν (3/2) A v) (hv : i ≤ v) :
    g τ i ≤ A^2 * (((2:ℝ)^v / 2^i)^3) * g τ v := by
  rw [div_eq_mul_inv ((2:ℝ)^v) ((2:ℝ)^i),← pow_sub₀ 2 two_ne_zero hv]
  exact h.axial_top (Nat.add_sub_of_le hv)

def floor := Critical.Drop.axial (XY.freeState (betaChi/2)) 1 ^ 2

theorem floor_pos : 0 < floor :=
  sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) 1)

theorem lower (h : Adaptive.Record ν (3/2) A v) :
    (2:ℝ)^v * (floor/A) ≤ clock ν v := by
  have hu : floor ≤ leg τ 0 := Length.Ratio.floor τ.property (by simp)
  have hx := hu.trans (quadratic τ h (by omega))
  have hA := zero_lt_one.trans_le h.one
  rw [pow_zero,div_one] at hx
  rw [← mul_div_assoc,div_le_iff₀ hA,clock]
  exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ (2:ℝ)^v by positivity)).trans_eq
    (by unfold leg; ring)

def estimate (m v : ℕ) (a b : Site) :=
  (clock ν v)^m / factor m v * (g τ v + twoPoint ν (b-a))

theorem estimate_pos (m v : ℕ) (a b : Site) : 0 < estimate τ m v a b := by
  have ha := Length.Return.Active.band τ
  exact mul_pos (div_pos (pow_pos (Clock.clock_pos τ v) m) (factor_pos m v))
    (add_pos_of_pos_of_nonneg (ha.axial_pos _) (ha.twoPoint_nonneg _))

theorem initial (h : Adaptive.Record ν (3/2) A v)
    (a b : ↥(box N)) (m : ℕ) :
    (Marked.law G 1 a b).real Set.univ ≤ (A/floor)^m * estimate τ m v a.val b.val := by
  have hA := zero_lt_one.trans_le h.one
  have hf := floor_pos
  have ht : (2:ℝ)^v ≤ A/floor * clock ν v := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hf]
    have hu := lower τ h
    rw [← mul_div_assoc,div_le_iff₀ hA,mul_comm _ A] at hu
    exact hu
  have hg : factor m v ≤ (A/floor)^m * (clock ν v)^m := by
    rw [← mul_pow]
    exact (pow_le_pow_right₀ (one_le_pow₀ one_le_two)
      (Nat.sub_le m 3)).trans (pow_le_pow_left₀ (by positivity) ht m)
  rw [Marked.law_real _ _ _ zero_le_one,estimate,← mul_assoc,← mul_div_assoc]
  have hx := Length.Return.Active.band τ
  refine (Length.Arrival.response_le (Length.in_band τ.property).1.le le_rfl a b).trans ?_
  exact (le_add_of_nonneg_left (hx.axial_nonneg _)).trans
    (le_mul_of_one_le_left (add_nonneg (hx.axial_nonneg _) (hx.twoPoint_nonneg _))
      ((one_le_div (factor_pos m v)).mpr hg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
