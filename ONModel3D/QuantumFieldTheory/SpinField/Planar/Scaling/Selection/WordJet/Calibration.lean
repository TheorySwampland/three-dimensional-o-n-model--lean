module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Leg
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! Construction of the finite-table quotient. Choose the formal root
with constant coefficient one by binomial substitution. The reference
pair is a separate reading from the conditioned marked numerator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open PowerSeries

/-- The formal square root of a reference in units of its own zero
coefficient. It is only used on inputs with constant coefficient one. -/
def referenceRoot (u : PowerSeries ℝ) : PowerSeries ℝ :=
  (binomialSeries ℝ (1/2 : ℝ)).subst (u-1)

theorem referenceRoot_unit {u : PowerSeries ℝ} (h : coeff 0 u = 1) :
    coeff 0 (referenceRoot u) = 1 := by
  have h₀ : MvPowerSeries.constantCoeff (u-1 : PowerSeries ℝ) = 0 := by
    change constantCoeff (u-1) = 0
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, h, sub_self]
  rw [coeff_zero_eq_constantCoeff_apply]
  unfold referenceRoot
  change MvPowerSeries.constantCoeff (subst (u-1) (binomialSeries ℝ (1/2 : ℝ))) = 1
  rw [constantCoeff_subst_of_constantCoeff_zero h₀, binomialSeries_constantCoeff, map_one]

theorem referenceRoot_square {u : PowerSeries ℝ} (h : coeff 0 u = 1) :
    referenceRoot u * referenceRoot u = u := by
  have h₀ : HasSubst (u-1) := HasSubst.of_constantCoeff_zero' (by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, h, sub_self])
  have he : binomialSeries ℝ (1/2 : ℝ) * binomialSeries ℝ (1/2 : ℝ) = 1 + X := by
    rw [← binomialSeries_add, show (1/2:ℝ) + 1/2 = ((1:ℕ) : ℝ) by norm_num,
      binomialSeries_nat, pow_one]
  unfold referenceRoot
  rw [← subst_mul h₀, he, ← coe_substAlgHom h₀, map_add, map_one, substAlgHom_X, add_sub_cancel]

/-- The branch and the square determine the root even if the original
graded series has zero radius of convergence. -/
theorem referenceRoot_unique {u v : PowerSeries ℝ} (h : coeff 0 u = 1)
    (hv : coeff 0 v = 1) (he : v*v = u) :
    v = referenceRoot u := by
  have hi : IsUnit (v + referenceRoot u) := by
    rw [isUnit_iff_constantCoeff, map_add, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply (referenceRoot u), hv, referenceRoot_unit h]
    norm_num
  apply hi.mul_left_cancel
  rw [show (v + referenceRoot u) * v = v*v + referenceRoot u * v by ring,
    show (v + referenceRoot u) * referenceRoot u =
      referenceRoot u * referenceRoot u + referenceRoot u * v by ring,
    he, referenceRoot_square h]

/-- Normalized unconditioned data on a supported original marginal atom.
The stationary marginal may give that atom zero mass. -/
structure Input where
  density : PowerSeries ℝ
  pair : PowerSeries ℝ
  marked : PowerSeries ℝ
  mass : ℝ
  reference : ℝ
  numerator : ℝ
  density_zero : coeff 0 density = 1
  pair_zero : coeff 0 pair = 1
  reference_pos : 0 < reference
  supported : mass = 0 → numerator = 0

namespace Input

variable (x : Input)

/-- The zero version on an atom of zero stationary mass causes no error. -/
def forecast : Leg where
  d := x.density
  u := referenceRoot x.pair
  f := (x.density * referenceRoot x.pair)⁻¹ * x.marked
  D := x.mass
  U := √x.reference
  F := x.numerator / (x.mass * √x.reference)
  marginal := x.density_zero
  root := referenceRoot_unit x.pair_zero
  branch := Real.sqrt_nonneg _

theorem marked_eq : x.forecast.d * x.forecast.u * x.forecast.f = x.marked := by
  have he : constantCoeff (x.density * referenceRoot x.pair) ≠ 0 := by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply (referenceRoot x.pair),
      x.density_zero, referenceRoot_unit x.pair_zero, one_mul]
    exact one_ne_zero
  unfold forecast
  dsimp only
  rw [← mul_assoc, PowerSeries.mul_inv_cancel _ he, one_mul]

theorem numerator_eq : x.forecast.D * x.forecast.U * x.forecast.F = x.numerator := by
  unfold forecast
  dsimp only
  by_cases h : x.mass = 0
  · rw [x.supported h, zero_div, mul_zero]
  exact mul_div_cancel₀ _ (mul_ne_zero h (Real.sqrt_pos.mpr x.reference_pos).ne')

theorem discrepancy_eq (m : ℕ) :
    x.forecast.discrepancy m = |x.mass - read m x.density| +
      |x.reference - read m x.pair| + |x.numerator - read m x.marked| := by
  rw [Leg.discrepancy, marked_eq, numerator_eq]
  unfold forecast
  dsimp only
  rw [referenceRoot_square x.pair_zero, Real.mul_self_sqrt x.reference_pos.le]

end Input
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
