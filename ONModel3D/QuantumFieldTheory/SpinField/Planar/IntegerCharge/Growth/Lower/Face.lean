module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower.Edge
import Mathlib.Tactic.FieldSimp

/-! Sum over the layers of each face. The gradient gain leaves one
inverse square root to sum, uniformly over the original radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower

open MeasureTheory NonGaussian Threshold Bridge.Prediction
open Scaling.Endpoint (power power_eq mirror layer layer_sum)
open StatisticalMechanics.Directional (adjacent card_adjacent)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℕ}

def layerFactor : ℝ := 10 * axialFactor * 36 * 64 ^ 2 * √64

def faceFactor : ℝ := 1 + 6 * (boxFactor + layerFactor)

theorem faceFactor_pos : 0 < faceFactor := by
  have ha := axialFactor_pos
  have hb := boxFactor_pos
  unfold faceFactor layerFactor
  positivity

theorem axial_le_product (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) :
    axial ν (3 * R) ≤ prefixMaximum ν R * power R * axial ν (3 * R) := by
  rw [power_eq hR]
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  exact le_mul_of_one_le_left (axial_nonneg hν _) (one_le_mul_of_one_le_of_one_le
    (one_le_prefixMaximum hν hR) (Real.one_le_rpow hr (by norm_num)))

private theorem layer_cost (hR : 0 < R) (A g : ℝ) :
    (10 * axialFactor * A * g / (R : ℝ)) *
      (36 * ((64 * R : ℕ) : ℝ)^2 * √((64 * R : ℕ) : ℝ)) =
      layerFactor * (A * power R * g) := by
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), layerFactor, power]
  field_simp

theorem face (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (e : Side) :
    twoPoint ν (mirror (64 * R) e 0) +
      (∑ x ∈ box (64 * R), ∑ y ∈ adjacent x,
        (twoPoint ν x - twoPoint ν (mirror (64 * R) e x)) *
          twoPoint ν (mirror (64 * R) e y - y)) ≤
        faceFactor * (prefixMaximum ν R * power R * axial ν (3 * R)) := by
  let g := axial ν (3 * R)
  let H := 10 * axialFactor * prefixMaximum ν R * g / R
  have hg : 0 ≤ g := axial_nonneg hν _
  have hh : 0 ≤ H := by
    have hu := zero_lt_one.trans_le (one_le_prefixMaximum hν hR)
    have hb := axialFactor_pos
    unfold H
    positivity
  rw [faceFactor, add_mul, one_mul, mul_assoc 6, add_mul]
  refine add_le_add ((origin hν R e).trans (axial_le_product hν hR)) ?_
  calc
    _ ≤ ∑ x ∈ box (64 * R), 6 * (g * twoPoint ν x + H *
        (√((layer (64 * R) e x : ℝ) + 1))⁻¹) := by
      refine Finset.sum_le_sum fun x hx => ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun y hy => edge hν hR e hx hy)).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast card_adjacent x)
      have := twoPoint_nonneg hν x
      change 0 ≤ g * twoPoint ν x + H * _
      positivity
    _ ≤ 6 * (g * boxSum ν (64 * R) +
        H * (36 * ((64 * R : ℕ) : ℝ)^2 * √((64 * R : ℕ) : ℝ))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (layer_sum e (by positivity)) hh)) (by norm_num)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ (layer_cost hR _ _).le) (by norm_num)
      exact (mul_le_mul_of_nonneg_left (box_bound hν hR) hg).trans_eq (by unfold g; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower
end
