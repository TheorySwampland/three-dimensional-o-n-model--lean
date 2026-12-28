module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Wave
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Majorant
import Mathlib.Tactic

/-! The time and transverse sums for the continuum susceptibility equal one absolutely convergent sum over all three-dimensional integer frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}

theorem summable_propagator (hr : 0 < r) (ht : 0 < t) :
    Summable (fun k => propagator r t k ^ 2) := by
  let b := max 1 (1/t)
  have hb : 1 ≤ b := le_max_left _ _
  have hn : 1 ≤ b * t := (div_le_iff₀ ht).mp (le_max_right _ _)
  refine (summable_majorant.mul_left (((r:ℝ)^2 * b)^2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun k => ?_)
  refine (pow_le_pow_left₀ (propagator_pos _ ht k).le (propagator_le hr hb ht hn k) 2).trans ?_
  rw [div_pow, ← pow_mul, show 2 * 2 = 4 by decide, majorant, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr (height_ge k))) (by positivity)

theorem sum_time_zero (r : ℕ) (t : ℝ) :
    (∑' j : ℤ, propagator r t (j,0) ^ 2) = row r t := by
  simp only [propagator, wave, Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero, row, pole]

theorem sum_time_mode (r : ℕ) (t : ℝ) (k : Mode) :
    (∑' j : ℤ, propagator r t (j,k.val) ^ 2) = row r (square k t) := by
  simp only [propagator, wave, row, pole, square, omega, mul_pow, Energy.length_sq, add_assoc]

theorem sum_propagator (hr : 0 < r) (ht : 0 < t) :
    (∑' k, propagator r t k ^ 2) = curvature r t := by
  let f (k : Momentum × ℤ) := propagator r t (k.2,k.1)^2
  have h : Summable f := (Equiv.prodComm Momentum ℤ).summable_iff.mpr
    (summable_propagator hr ht)
  have hh := ((summable_prod_of_nonneg (f := f) (fun _ => sq_nonneg _)).mp h).2
  have hm : (∑' k : Mode, row r (square k t)) =
      ∑' k : Mode, ∑' j : ℤ, propagator r t (j,k.val)^2 :=
    tsum_congr (fun k => (sum_time_mode _ _ k).symm)
  rw [← (Equiv.prodComm Momentum ℤ).tsum_eq]
  change (∑' k, f k) = _
  rw [h.tsum_prod, hh.tsum_eq_add_tsum_ite 0, curvature, hm]
  refine congrArg₂ (· + ·) (sum_time_zero _ _) ?_
  refine Eq.trans ?_ (tsum_subtype {k : Momentum | k ≠ 0} (fun k => ∑' j, f (k,j))).symm
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0 <;> simp [hk]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
