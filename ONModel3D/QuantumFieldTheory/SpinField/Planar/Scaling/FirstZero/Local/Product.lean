module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Comparison
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Power
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The marked identity is an equality of two entire products. Taking
their Cauchy coefficients avoids dividing by either generating series
at its zeros. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Filter FormalMultilinearSeries

private theorem product_power {a b : ℕ → ℂ}
    (ha : ∀ w : ℂ, Summable (fun i => a i * w^i))
    (hb : ∀ w : ℂ, Summable (fun i => b i * w^i)) :
    HasFPowerSeriesAt (fun w : ℂ => (∑' i, a i * w^i) * (∑' i, b i * w^i))
      (ofScalars ℂ (fun n => ∑ i ∈ Finset.range (n+1), a i * b (n-i))) 0 := by
  refine (expansion ?_).hasFPowerSeriesAt
  intro w
  refine (hasSum_sum_range_mul_of_summable_norm (ha w).norm (hb w).norm).congr_fun fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem cross_zero {a b j k : ℕ → ℂ}
    (ha : ∀ w : ℂ, Summable (fun i => a i * w^i))
    (hb : ∀ w : ℂ, Summable (fun i => b i * w^i))
    (hj : ∀ w : ℂ, Summable (fun i => j i * w^i))
    (hk : ∀ w : ℂ, Summable (fun i => k i * w^i))
    (he : ∀ w : ℂ, (∑' i, b i * w^i) * (∑' i, j i * w^i) =
      (∑' i, a i * w^i) * (∑' i, k i * w^i)) (n : ℕ) :
    cross a b j k n = 0 := by
  have h := (product_power hb hj).eq_formalMultilinearSeries_of_eventually
    (product_power ha hk) (Eventually.of_forall he)
  rw [cross, Finset.sum_sub_distrib, sub_eq_zero]
  exact congrFun (ofScalars_series_injective ℂ ℂ h) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
