module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Point
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble

/-! At a fixed fraction of the observation radius the magnetic
normalization and each power of the mesh change by bounded factors.
The bound holds for the actual integer quotient. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg

open Filter PhaseDiagram QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Planar.Stress.Fixed.Construction.Displacement (differences)
open Heated.Rigid.Truncate (high)
open Pairing (unit)

variable {β : ℝ}
local notation "ν" => XY.freeState β

open Planar.Stress.Fixed.Construction.Displacement.Report.White (floor_geometry)

private theorem quotient {r J : ℕ} (hJ : 1 ≤ J) (hr : J ≤ r) :
    (r:ℝ) ≤ (2*J:ℝ) * ((r/J:ℕ):ℝ) := by
  rcases hJ.eq_or_lt with h|h
  · subst J
    simpa using le_mul_of_one_le_left (Nat.cast_nonneg r : (0:ℝ) ≤ r) one_le_two
  exact_mod_cast (floor_geometry h hr).2.2.2

theorem at_div (hν : Detect.Row β ν) (ha : Determinant.AxialPower β)
    (J : ℕ) (hJ : 1 ≤ J) (p m : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ k : Fin 2, ∀ I : List (Fin 3), I.length ≤ m →
      high β p (differences I (fun σ => (σ 0).val k)) (r/J) ≤ C * unit ν r / (r:ℝ)^I.length := by
  obtain ⟨C,hC,h⟩ := point_at hν ha p m hp
  obtain ⟨D,hD,hd⟩ := growth hν ha
  have hL : 1 ≤ (2*J:ℝ) := by exact_mod_cast (show 1 ≤ 2*J by omega)
  have hL' := zero_lt_one.trans_le hL
  refine ⟨C * (D * (2*J:ℝ)) * (2*J:ℝ)^m,by positivity,?_⟩
  filter_upwards [(Nat.tendsto_div_const_atTop (Nat.ne_of_gt hJ)).eventually h,
    eventually_ge_atTop J] with r hr hr' k I hI
  have hw : 1 ≤ r/J := (Nat.le_div_iff_mul_le hJ).mpr (by simpa using hr')
  have hw' : 0 < ((r/J:ℕ):ℝ) := Nat.cast_pos.mpr hw
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr (hJ.trans hr')
  have hu := positive hν r
  have hq := quotient hJ hr'
  have h₁ : unit ν (r/J) ≤ D * (2*J:ℝ) * unit ν r := by
    apply le_of_mul_le_mul_left _ hw'
    exact (hd _ _ hw (Nat.div_le_self r J)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hu.le) hD.le).trans_eq (by ring))
  have h₂ : (r:ℝ)^I.length ≤ (2*J:ℝ)^m * ((r/J:ℕ):ℝ)^I.length := by
    refine (pow_le_pow_left₀ hr₀.le hq I.length).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hI) (by positivity)
  refine (hr k I hI).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC.le) h₂
    (by positivity) (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg
