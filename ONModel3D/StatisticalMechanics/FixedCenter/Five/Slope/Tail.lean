module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Integrate positive monomials first and only then take the limit of the
partial sums. Every degree above zero pays at least half its endpoint value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set Filter
open scoped Topology

local notation "U" => Set.Icc (0 : ℝ) 1

def countTail (a : ℕ → ℝ) (K : ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, if K < n then a n * r^n * n else 0

namespace Expansion

variable {a : ℕ → ℝ} {A A' : ℝ → ℝ}

theorem sum_count (h : Expansion a A A') {x : ℝ} (hx : x ∈ U) :
    HasSum (fun n : ℕ => a n * x ^ n * n) (A' x * x) := by
  refine ((h.slope x hx).mul_right x).congr_fun fun n => ?_
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

theorem sum_tail (h : Expansion a A A') (K : ℕ) {x : ℝ} (hx : x ∈ U) :
    HasSum (fun j : ℕ => a (j+(K+1)) * x ^ (j+(K+1)) * (j+(K+1) : ℕ)) (countTail a K x) := by
  let f (n : ℕ) := if K < n then a n * x ^ n * n else (0 : ℝ)
  have hs : Summable f := by
    refine ((h.sum_count hx).summable.indicator {n | K < n}).congr fun n => ?_
    simp only [f, indicator, mem_ofPred_eq]
  have hp : ∑ i ∈ Finset.range (K+1), f i = 0 := Finset.sum_eq_zero fun i hi =>
    ite_eq_right (not_lt.mpr (Finset.mem_range_succ_iff.mp hi))
  have ht := (hasSum_nat_add_iff' (K+1)).mpr hs.hasSum
  rw [hp, sub_zero] at ht
  exact ht.congr_fun fun j => (ite_eq_left (by omega : K < j+(K+1))).symm

theorem payment (h : Expansion a A A') {n : ℕ} (hn : 0 < n) :
    a n ≤ 2 * ∫ x in U, a n * x ^ n * n := by
  rw [integral_mul_const, integral_const_mul, integral_unit_pow]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hn' (h.pos n)]

theorem endpoint (h : Expansion a A A') (K : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g U)
    (hu : ∀ x ∈ U, countTail a K x ≤ g x) :
    A 1 - low a K 1 ≤ 2 * ∫ x in U, g x := by
  have ht : HasSum (fun j => a (j + (K+1))) (A 1 - low a K 1) := by
    simpa only [one_pow, mul_one, low_eq] using
      (hasSum_nat_add_iff' (K+1)).mpr (h.value 1 (right_mem_Icc.mpr zero_le_one))
  let m := fun j => j+(K+1)
  let f := fun (j : ℕ) (x : ℝ) => a (m j) * x ^ (m j) * m j
  have hf (j : ℕ) : ContinuousOn (f j) U := by unfold f; fun_prop
  refine le_of_tendsto' ht fun s => ?_
  have hh : (∫ x in U, ∑ j ∈ s, f j x) ≤ ∫ x in U, g x := by
    refine integral_unit_mono (continuousOn_finsetSum _ fun j _ => hf j) hg fun x hx => ?_
    refine le_trans ?_ (hu x hx)
    rw [← (h.sum_tail K hx).tsum_eq]
    exact (h.sum_tail K hx).summable.sum_le_tsum s fun i _ =>
      mul_nonneg (mul_nonneg (h.pos _) (pow_nonneg hx.1 _)) (Nat.cast_nonneg _)
  rw [integral_finsetSum _ fun j _ => (hf j).integrableOn_Icc] at hh
  refine (Finset.sum_le_sum (s := s) (fun j _ => h.payment (n := m j)
    (by unfold m; omega))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hh zero_le_two

end Expansion

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
