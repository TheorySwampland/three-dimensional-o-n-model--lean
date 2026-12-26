module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Mean

/-! A vanishing block of strengths supports only zero count. In a
block of at most twelve sides the largest count controls the entire
block tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing

open MeasureTheory Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} {S : Finset (Side E)} {B z : ℝ}
  {k c k' c' : Side E → ℝ}

theorem split_count (hS : S.card ≤ 12) (B : ℝ) (n : Flow (Side E)) :
    (if B/4 < count S n then count S n else 0) ≤
      12 * ∑ i ∈ S, (if B/48 < count {i} n then count {i} n else 0) := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h, count]
  obtain ⟨i,hi,hm⟩ := exists_max_image _ (fun j => count {j} n) h
  have hmax : count S n ≤ 12 * count {i} n := by
    have hs : (S.card : ℝ) ≤ 12 := by exact_mod_cast hS
    have he : count S n = ∑ j ∈ S, count {j} n := by simp only [count_singleton]; rfl
    rw [he]
    refine (sum_le_card_nsmul _ _ _ hm).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (count_nonneg _ _)
  split
  · rename_i hu
    have hk : B/48 < count {i} n := by linarith only [hu, hmax]
    have he := single_le_sum (f := fun j => if B/48 < count {j} n then count {j} n else 0)
      (fun j _ => trunc_nonneg _ _ _) hi
    rw [ite_eq_left hk] at he
    exact hmax.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => trunc_nonneg _ _ _)

variable [Fintype V] [Fintype E] (u v : E → V)

theorem zero (t : E → ℝ) (c : Side E → ℝ) (B : ℝ) (h : ∀ i ∈ S, k i = 0) :
    tail u v k c t S B = 0 := by
  unfold tail
  refine (hasSum_zero.congr_fun fun n => ?_).tsum_eq
  by_cases hn : Chain.normal u v k (step c) t n = 0
  · simp [Chain.law, hn]
  have hz : count S n = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have he : Likelihood.bump k i 1 = k := by
      funext j
      by_cases hj : j = i
      · rw [hj, Likelihood.bump_apply, h i hi, zero_mul]
      exact Likelihood.bump_other hj _ _
    have hh := Likelihood.normal_bump u v k (step c) t n i 1
    rw [he, one_mul] at hh
    exact Real.exp_injective ((mul_left_cancel₀ hn (hh.symm.trans (mul_one _).symm)).trans
      Real.exp_zero.symm)
  simp [hz]

theorem split_le (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ)
    (hS : S.card ≤ 12) (B : ℝ) :
    tail u v k c t S (B/4) ≤ 12 * ∑ i ∈ S, tail u v k c t {i} (B/48) := by
  have hh := (hasSum_sum (s := S)
    (fun i _ => hasSum_tail u v hk hc t {i} (B/48))).mul_left (12:ℝ)
  refine hasSum_le (fun n => ?_) (hasSum_tail u v hk hc t S (B/4)) hh
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (split_count hS B n) (Chain.law_nonneg _ _ hk (step_nonneg hc) _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing
end
