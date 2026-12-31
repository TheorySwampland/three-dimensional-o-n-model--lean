module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis

/-! Reflection in a plane at distance h pairs the spin with the same
component at distance 2h. A relative axial bound then controls all
inner mirrors by a single multiple of the outer spin normalization. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg

open PhaseDiagram QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Planar.Stress.Fixed.Shell (mirror)
open Pairing (unit)
open NonGaussian.Threshold (axial)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable {β : ℝ}
local notation "ν" => XY.freeState β

theorem positive (hν : Detect.Row β ν) (r : ℕ) : 0 < unit ν r :=
  Real.sqrt_pos.mpr (free_axial_pos hν.pos r)

theorem growth (hν : Detect.Row β ν) (ha : Determinant.AxialPower β) :
    ∃ D > (0:ℝ), ∀ s r : ℕ, 1 ≤ s → s ≤ r →
      (s:ℝ) * unit ν s ≤ D * ((r:ℝ) * unit ν r) := by
  obtain ⟨η,C,hη,hC,hg⟩ := ha
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,fun s r hs hsr => ?_⟩
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have h := (one_le_div hs').mpr (Nat.cast_le.mpr hsr)
  have har : 0 < axial ν r := free_axial_pos hν.pos r
  have has : 0 < axial ν s := free_axial_pos hν.pos s
  have hg' := (hg s r hs hsr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h
      (by linarith only [hη] : 3/2-η ≤ (2:ℝ))) hC.le) har.le)
  rw [Real.rpow_two] at hg'
  unfold unit
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt has.le,Real.sq_sqrt har.le,Real.sq_sqrt hC.le]
  exact (mul_le_mul_of_nonneg_left hg' (sq_nonneg (s:ℝ))).trans_eq (by field_simp)

theorem mirror_le (hν : Detect.Row β ν) (r : ℕ) (k : Fin 2) :
    mirror ν (fun σ => (σ 0).val k) r ≤ unit ν r := by
  have he : axisReflection 2 (2*(r:ℤ)) (0 : Site) = Pi.single 2 (↑(2*r : ℕ) : ℤ) := by
    funext j
    by_cases hj : j = 2
    · subst j
      simp [axisReflection]
    simp [axisReflection,hj]
  have hr := free_regular ⟨hν.pos,hν.le⟩
  unfold mirror unit
  simp only [Function.comp_apply,he]
  apply Real.sqrt_le_sqrt
  refine le_trans (b := Critical.Drop.axial ν (2*r) / 2) (le_of_eq ?_)
    ((half_le_self (free_axial_pos hν.pos _).le).trans (hr.axial_antitone (by omega)))
  simpa only [sub_zero,hr.axial_eq,show ((2 : ℕ+) : ℝ) = 2 by norm_num] using
    hr.symmetric.coordinate_pair hr.reflection.stationary k 0 (Pi.single 2 (↑(2*r : ℕ) : ℤ))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg
