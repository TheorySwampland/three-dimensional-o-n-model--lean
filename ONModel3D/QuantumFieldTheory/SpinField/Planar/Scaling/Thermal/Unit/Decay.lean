module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Result
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.Count
import Mathlib.Analysis.PSeries

/-! Absolute thermal bounds at the free susceptibility threshold.
They use the strict critical magnetic decay power and no scaling limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi twoPoint)
open NonGaussian.Charge.Tail (radius radius_sub)
open IntegerCharge.Growth (bubble)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem p_power (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ n : ℕ, p ν n ≤ C * (1 + (n : ℝ)) ^ (-1 - ε) := by
  obtain ⟨ε,hε,C,hC,h,_⟩ := Decay.Planar.boundary_power hν
  refine ⟨ε,C,hε,hC,fun n => (p_le_axial hν n).trans ((h _).trans ?_)⟩
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_right ?_ _) (by linarith only [hε])) hC.le
  simpa using QFTInfra.LatticeMaximalCorrelation.coord_le_dist_zero
    (Pi.single 0 (n : ℤ)) 0

theorem p_summable (hν : IsFreeBoundaryState betaChi ν) : Summable (p ν) := by
  obtain ⟨ε,C,hε,_,h⟩ := p_power hν
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (show -1 - ε < -1 by linarith))
  refine Summable.of_nonneg_of_le (p_nonneg ν) h ?_
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hs.mul_left C

theorem heatCov_first_moment (hν : IsFreeBoundaryState betaChi ν) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) * heatCov ν n) := by
  obtain ⟨ε,C,hε,_,h⟩ := p_power hν
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (show -1 - 2*ε < -1 by linarith))
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (heatCov_nonneg hν n)) (fun n => ?_) (hs.mul_left (C^2))
  rw [← p_sq hν]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p_nonneg ν n) (h n) 2)
    (by positivity : 0 ≤ 1 + (n : ℝ))).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), mul_left_comm,
    mul_comm (1 + (n : ℝ))]
  rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℝ), ← Real.rpow_add_one
    (by positivity : 1 + (n : ℝ) ≠ 0)]
  push_cast
  ring_nf

/-- The magnetic bubble in a cubic window grows strictly slower than
the radius. This controls sums over transverse and longitudinal offsets
of pairs of bonds. -/
theorem bubble_upper (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α A : ℝ, 0 < α ∧ α < 1 ∧ 0 < A ∧
      ∀ R : ℕ, bubble ν R ≤ A * ((R : ℝ) + 1) ^ (1 - α) := by
  obtain ⟨ε,hε,C,hC,h,_⟩ := Decay.Planar.boundary_power hν
  let α := min (2 * ε) (1/2)
  have ha : 0 < α := lt_min (by positivity) (by norm_num)
  have hb : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hc : 0 < 1 - α := sub_pos.mpr hb
  let g (r : ℕ) := (C * (1 + (r:ℝ)) ^ (-1 - ε)) ^ 2
  refine ⟨α,26 * C^2 / (1 - α),ha,hb,by positivity,fun R => ?_⟩
  have hu (x : Site) : twoPoint ν x ^ 2 ≤ g (radius x) := by
    have he : (radius x : ℝ) = dist x 0 := by simpa only [sub_zero] using radius_sub x 0
    unfold g
    rw [he]
    exact pow_le_pow_left₀ (NonGaussian.Threshold.twoPoint_nonneg hν x) (h x) 2
  have hw (r : ℕ) : (1 + (r:ℝ)) ^ 2 * g r ≤ C^2 * ((r:ℝ)+1) ^ (-α) := by
    have hr : 0 < 1 + (r:ℝ) := by positivity
    unfold g
    rw [mul_pow, mul_left_comm, ← Real.rpow_mul_natCast hr.le, ← Real.rpow_natCast (1 + (r:ℝ)),
      ← Real.rpow_add hr, add_comm (r : ℝ)]
    refine mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg r)) ?_)
      (sq_nonneg _)
    push_cast
    linarith only [show α ≤ 2 * ε from min_le_left _ _]
  have hs := Decay.Deficit.Table.Position.sum_rpow_le ha.le hb (R+1)
  rw [Nat.cast_add, Nat.cast_one] at hs
  refine (Finset.sum_le_sum (s := box R) (fun x _ => hu x)).trans
    ((Decay.Far.box_radial (g := g) (fun _ => sq_nonneg _) R).trans ?_)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range (R+1))
    (fun r _ => hw r)) (by norm_num : (0 : ℝ) ≤ 26)).trans ?_
  rw [← Finset.mul_sum, ← mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
