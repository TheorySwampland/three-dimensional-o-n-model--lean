module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Scale

/-! Scaling the terminal strengths generates the joint count statistic for the full chain law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count

open Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {m : ℕ}
  {k : Side E → ℝ} {c : Chain.Step E m → ℝ} {B L K : ℝ}

omit [Fintype V] in
theorem weight_scale (u v : E → V) (k : Side E → ℝ) (c : Chain.Step E m → ℝ)
    (t : E → ℝ) (r : Side E → ℝ) (n : Flow (Side E)) :
    Chain.weight u v (Arrow.scale k r 1) c t n =
      Chain.weight u v k c t n * Real.exp (Arrow.load r n) := by
  rw [Chain.weight, Chain.weight, Chain.base, Arrow.atom_scale, one_mul, mul_right_comm]
  rfl

theorem hasSum_scale (u v : E → V) (k : Side E → ℝ) (hc : 0 ≤ c)
    (t : E → ℝ) (r : Side E → ℝ) :
    HasSum (fun n => Chain.law u v k c t n * Real.exp (Arrow.load r n))
      (Chain.Z u v (Arrow.scale k r 1) c t / Chain.Z u v k c t) := by
  refine ((Chain.hasSum_weight u v (Arrow.scale k r 1) c t).div_const
    (Chain.Z u v k c t)).congr_fun fun n => ?_
  rw [weight_scale, Chain.law_eq u v k hc, div_mul_eq_mul_div]

omit [Fintype V] [Fintype E] in
theorem bias_scale (k : Side E → ℝ) (c : Chain.Step E m → ℝ) (r : Side E → ℝ) :
    Chain.strength (Arrow.scale k r 1) c =
      XY.Current.bias (Chain.strength k c) (Chain.strength r 0) := by
  funext i
  cases i <;> simp [Chain.strength, Arrow.scale, XY.Current.bias]

theorem ratio_scale (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c)
    {r : Side E → ℝ} (hr : 0 ≤ r) :
    Chain.Z u v (Arrow.scale k r 1) c 0 / Chain.Z u v k c 0 ≤
      Real.exp (∑ i, k i * (Real.exp (r i) - 1)) := by
  have h := XY.Current.exponential_bound (Chain.χ u v) (Chain.strength_nonneg hk hc)
    (Chain.strength_nonneg (m := m) hr le_rfl)
  rw [(XY.Current.hasSum_exponential _ _ _).tsum_eq] at h
  rw [Chain.Z_zero, Chain.Z_zero, bias_scale]
  refine h.trans_eq ?_
  rw [Fintype.sum_sum_type]
  simp [Chain.strength]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count
end
