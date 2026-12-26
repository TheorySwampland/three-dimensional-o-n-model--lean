module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Normal

/-! The total count on a block is summable, by an exponential moment
on each affected terminal. All comparisons below are also valid when
one or more terminal strengths vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing

open MeasureTheory Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} {S : Finset (Side E)} {B z : ℝ}
  {k c k' c' : Side E → ℝ}

theorem step_nonneg (hc : 0 ≤ c) : 0 ≤ step c := fun i => hc i.1

theorem count_nonneg (S : Finset (Side E)) (n : Flow (Side E)) : 0 ≤ count S n :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem count_singleton (i : Side E) (n : Flow (Side E)) :
    count {i} n = (Arrow.total n i : ℝ) := by
  simp [count]

theorem total_le_count {i : Side E} (hi : i ∈ S) (n : Flow (Side E)) :
    (Arrow.total n i : ℝ) ≤ count S n :=
  single_le_sum (f := fun j => (Arrow.total n j : ℝ)) (fun _ _ => Nat.cast_nonneg _) hi

theorem trunc_nonneg (S : Finset (Side E)) (B : ℝ) (n : Flow (Side E)) :
    0 ≤ (if B < count S n then count S n else 0) :=
  ite_nonneg (count_nonneg _ _) le_rfl

variable [Fintype V] [Fintype E] (u v : E → V)

theorem nonneg (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) (S : Finset (Side E)) (B : ℝ) :
    0 ≤ tail u v k c t S B :=
  tsum_nonneg fun n =>
    mul_nonneg (Chain.law_nonneg u v hk (step_nonneg hc) t n) (trunc_nonneg S B n)

theorem measurable_tail {X : Type*} [MeasurableSpace X]
    {k c : X → Side E → ℝ} {t : X → E → ℝ} (hk : Measurable k) (hc : Measurable c)
    (ht : Measurable t) (S : Finset (Side E)) (B : ℝ) :
    Measurable (fun x => tail u v (k x) (c x) (t x) S B) := by
  have hs : Measurable (fun x => step (c x)) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i.1).comp hc
  exact Measurable.tsum fun n => (Chain.measurable_law u v hk hs ht n).mul measurable_const

theorem hasSum_exp (k c : Side E → ℝ) (t : E → ℝ) (i : Side E) (a : ℝ) :
    HasSum (fun n => Chain.law u v k (step c) t n * Real.exp (a * Arrow.total n i))
      (Chain.partition u v (Likelihood.bump k i a) (step c) t / Chain.partition u v k (step c) t) := by
  refine ((Chain.hasSum_normal u v (Likelihood.bump k i a) (step c) t).div_const
    (Chain.partition u v k (step c) t)).congr_fun fun n => ?_
  rw [Chain.law, Likelihood.normal_bump, div_mul_eq_mul_div]

theorem summable_total (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) (i : Side E) :
    Summable (fun n => Chain.law u v k (step c) t n * (Arrow.total n i : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg
    (Chain.law_nonneg _ _ hk (step_nonneg hc) _ _) (Nat.cast_nonneg _))
    (fun n => ?_) (hasSum_exp u v k c t i 1).summable
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (Chain.law_nonneg _ _ hk (step_nonneg hc) _ _)

theorem summable_count (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) (S : Finset (Side E)) :
    Summable (fun n => Chain.law u v k (step c) t n * count S n) := by
  simp only [count, mul_sum]
  exact summable_sum fun i _ => summable_total u v hk hc t i

theorem hasSum_tail (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) (S : Finset (Side E)) (B : ℝ) :
    HasSum (fun n => Chain.law u v k (step c) t n *
      (if B < count S n then count S n else 0)) (tail u v k c t S B) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg
    (Chain.law_nonneg _ _ hk (step_nonneg hc) _ _) (trunc_nonneg _ _ _))
    (fun n => ?_) (summable_count u v hk hc t S)
  refine mul_le_mul_of_nonneg_left ?_ (Chain.law_nonneg _ _ hk (step_nonneg hc) _ _)
  split
  · exact le_rfl
  exact count_nonneg _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing
end
