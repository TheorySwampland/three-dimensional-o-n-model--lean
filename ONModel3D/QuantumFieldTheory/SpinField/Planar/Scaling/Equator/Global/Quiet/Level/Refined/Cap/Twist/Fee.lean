module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! The sum over levels is bounded even at the conserved twist,
because the window separation factor decays geometrically toward
the coarse end. It tends to zero above that threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Finset Filter
open scoped Topology

variable {p q : ℝ}

def fee (p q : ℝ) (N : ℕ) := p^N + ∑ n ∈ range (N+1), p^n*q^(N-n)

theorem fee_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Ico (0:ℝ) 1) (N : ℕ) :
    fee p q N ≤ 1 + (1-q)⁻¹ := by
  have hs := summable_geometric_of_lt_one hq.1 hq.2
  have hv := hs.sum_le_tsum (range (N+1)) (fun _ _ => pow_nonneg hq.1 _)
  rw [tsum_geometric_of_lt_one hq.1 hq.2,← sum_range_reflect] at hv
  refine add_le_add (pow_le_one₀ hp.1 hp.2) (le_trans ?_ hv)
  refine sum_le_sum fun n _ => ?_
  rw [Nat.add_sub_cancel]
  exact mul_le_of_le_one_left (pow_nonneg hq.1 _) (pow_le_one₀ hp.1 hp.2)

theorem fee_limit (hp : p ∈ Set.Ico (0:ℝ) 1) (hq : q ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fee p q) atTop (𝓝 0) := by
  let r := max p q
  have hr : 0 ≤ r := hp.1.trans (le_max_left _ _)
  have ht : r < 1 := max_lt hp.2 hq.2
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.1 hp.2).add
    ((tendsto_self_mul_const_pow_of_lt_one hr ht).add (tendsto_pow_atTop_nhds_zero_of_lt_one hr ht))
  rw [zero_add,zero_add] at hh
  apply squeeze_zero _ _ hh
  · intro N
    exact add_nonneg (pow_nonneg hp.1 _) (sum_nonneg fun n _ =>
      mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg hq.1 _))
  intro N
  refine add_le_add le_rfl ?_
  have he : (N:ℝ)*r^N + r^N = ∑ _n ∈ range (N+1), r^N := by
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring
  rw [he]
  refine sum_le_sum fun n hn => ?_
  have hv := Nat.le_of_lt_succ (mem_range.mp hn)
  exact (mul_le_mul (pow_le_pow_left₀ hp.1 (le_max_left p q) n)
    (pow_le_pow_left₀ hq.1 (le_max_right p q) (N-n)) (pow_nonneg hq.1 _)
    (pow_nonneg hr _)).trans_eq (by rw [← pow_add,Nat.add_sub_of_le hv])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
