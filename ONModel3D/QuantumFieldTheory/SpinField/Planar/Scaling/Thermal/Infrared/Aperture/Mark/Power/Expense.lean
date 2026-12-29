module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A separated tuple is charged in the units of the reference
radius. The smaller radius may be any prescribed fixed dyadic offset. -/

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


private theorem convert_units {P Q R S y t b u : ℝ}
    (hm : 3 ≤ m) (hC : 0 ≤ C) (hR : 0 < R) (hS : 0 < S) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hh : y ≤ P * (R/S)^2 * b) (hu : t ≤ Q * (R/S)^3 * u) :
    (S^3)^m * (C * y^m * t) ≤ C * P^m * Q *
      (S^(m-3) * ((R^3*b)^m / R^(m-3) * u)) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hh m) hC) hu ht
    (mul_nonneg hC (pow_nonneg (hy.trans hh) m))) (by positivity :
      0 ≤ (S^3)^m)).trans_eq ?_
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  simp only [mul_pow,div_pow]
  field_simp
  ring

def rate (A C : ℝ) (u m : ℕ) :=
  C * (72 * A * ((2:ℝ)^(u+2))^2)^m * (A^2 * ((2:ℝ)^u)^3)

theorem rate_pos (hA : 0 < A) (hC : 0 < C) (u m : ℕ) : 0 < rate A C u m := by
  unfold rate
  positivity

theorem expense (h : Adaptive.Record ν (3/2) A v) (hC : 0 ≤ C)
    (hm : 3 ≤ m) {u : ℕ} (hi : 2 ≤ i) (hv : i+u ≤ v) (a b : Site) :
    (((2:ℝ)^(i+u))^3)^m *
      (C * (72 * amplitude ν (2^i/4))^m * (axial ν (2^i) + twoPoint ν (b-a))) ≤
      rate A C u m * (factor m (i+u) * estimate τ m v a b) := by
  have hA := zero_lt_one.trans_le h.one
  have ha := Length.Return.Active.band τ
  have hq := ha.twoPoint_nonneg (b-a)
  have hg : 1 ≤ A^2 * (((2:ℝ)^v / 2^i)^3) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one)
      (one_le_pow₀ ((one_le_div (by positivity)).mpr
        (pow_le_pow_right₀ one_le_two (by omega))))
  have hu : axial ν (2^i) + twoPoint ν (b-a) ≤
      A^2 * ((2:ℝ)^u)^3 * (((2:ℝ)^v/2^(i+u))^3) * (g τ v + twoPoint ν (b-a)) := by
    refine (add_le_add (cubic τ h (show i ≤ v by omega)) (le_mul_of_one_le_left hq hg)).trans_eq ?_
    rw [← mul_add]
    congr 1
    rw [mul_assoc,← mul_pow,pow_add]
    field_simp
  have hl : 72 * amplitude ν (2^i/4) ≤
      72 * A * ((2:ℝ)^(u+2))^2 * (((2:ℝ)^v/2^(i+u))^2) * leg τ v := by
    have hi' : (2:ℕ)^i / 4 = 2^(i-2) := by
      rw [show i = i-2+2 by omega]
      simp [pow_add]
    rw [hi']
    refine (mul_le_mul_of_nonneg_left (quadratic τ h (show i-2 ≤ v by omega))
      (by norm_num : (0:ℝ) ≤ 72)).trans_eq ?_
    have he : (2:ℝ)^(i+u) = 2^(i-2) * 2^(u+2) := by rw [← pow_add]; congr 1; omega
    rw [he]
    field_simp
  exact convert_units hm hC (by positivity) (by positivity)
    (mul_nonneg (by norm_num) (ha.amplitude_pos _).le)
    (add_nonneg (ha.axial_nonneg _) hq) hl hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
