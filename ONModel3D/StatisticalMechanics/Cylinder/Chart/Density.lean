module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Normalization
import Mathlib.Tactic

/-! Matching the Gaussian density to the leading heat trace and the ordered rotation law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open ProbabilityTheory FixedCenter.Large.Radial

variable {ρ : ℝ} {r : ℕ}

def multiplier (N : ℕ+) (ρ : ℝ) (r : ℕ) : ℝ := Shape.coefficient N ρ r / area N

def profile (ρ : ℝ) (r : ℕ) (a : Field N) : ℝ :=
  Real.exp (-ρ * (∑ i, a i ^ 2) / (2 * r) - Shape.d N * Shape.B r)

theorem multiplier_pos (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    0 < multiplier N ρ r := div_pos (Shape.coefficient_pos N hρ hr) area_pos

theorem continuous_profile (N : ℕ+) (ρ : ℝ) (r : ℕ) :
    Continuous (profile (N := N) ρ r) := by unfold profile; fun_prop

theorem density_const (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    (Real.sqrt (2 * Real.pi * (r / ρ)))⁻¹ ^ (N.val - 1) =
      ((ρ / r) ^ Shape.d N / (area N * Shape.cN N)) := by
  rw [inv_pow, Shape.sqrt_pow N (by positivity), ← Real.inv_rpow (by positivity),
    area_mul_cN, ← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

theorem profile_eq (N : ℕ+) (ρ : ℝ) (r : ℕ) (a : Field N) :
    multiplier N ρ r * profile ρ r a =
    ((ρ / r) ^ Shape.d N / (area N * Shape.cN N)) *
      Real.exp (-ρ * (∑ i, a i ^ 2) / (2 * r)) := by
  rw [multiplier, Shape.coefficient, profile, Real.exp_sub]
  have hp := Real.exp_pos (Shape.d N * Shape.B r)
  have ha : 0 < area N := area_pos
  have hc := Shape.cN_pos N
  field_simp

theorem product_density (hρ : 0 < ρ) (hr : 0 < r) (a : Field N) :
    ∏ i, gaussianPDFReal 0 ((r:ℝ) / ρ).toNNReal (a i) =
      multiplier N ρ r * profile ρ r a := by
  simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal _ (by positivity : 0 ≤ (r:ℝ) / ρ),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_axis, ← Real.exp_sum]
  rw [density_const N hρ hr, profile_eq]
  congr 2
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
