module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Shell.Gauge.Definition
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Each factor of the ordered product pays for its own shell and
the remaining tail. The error from the opposite direction is then
bounded by the total mass times a uniform exponential bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Shell

variable {K : Type*} [LinearOrder K] {m : K → ℝ} {T η : ℝ}

private theorem sum_tail (hm : 0 ≤ m) (hs : ∀ j, m j ≤ 1 / 8) (s : Finset K) :
    4 * (∑ j ∈ s, m j * ∏ k ∈ s.filter (fun k => j ≤ k), (1 + 8 * m k)) ≤
      (∏ j ∈ s, (1 + 8 * m j)) - 1 := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hlt ih =>
    have hi : i ∉ s := fun h => (hlt i h).false
    have he : (insert i s).filter (fun k => i ≤ k) = insert i s := by
      refine Finset.filter_true_of_mem ?_
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact le_rfl
      · exact (hlt k hk).le
    have htail :
        (∑ j ∈ s, m j * ∏ k ∈ (insert i s).filter (fun k => j ≤ k), (1 + 8 * m k)) =
          ∑ j ∈ s, m j * ∏ k ∈ s.filter (fun k => j ≤ k), (1 + 8 * m k) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.filter_insert, ite_eq_right (hlt j hj).not_ge]
    have hp : 0 ≤ ∏ j ∈ s, (1 + 8 * m j) :=
      Finset.prod_nonneg fun j _ => add_nonneg zero_le_one (mul_nonneg (by norm_num) (hm j))
    have hm' : 4 * m i * (1 + 8 * m i) ≤ 8 * m i := by
      nlinarith only [mul_le_mul_of_nonneg_left (hs i) (show 0 ≤ m i from hm i)]
    rw [Finset.sum_insert hi, he, htail, Finset.prod_insert hi]
    linarith only [ih, mul_le_mul_of_nonneg_right hm' hp]

variable [Fintype K]

theorem tail_boost_le (hm : 0 ≤ m) (hs : ∀ j, m j ≤ 1 / 8) (i : K) :
    4 * (∑ j ∈ Finset.univ.filter (fun j => i ≤ j), m j * boost m j) ≤ boost m i - 1 := by
  let s := Finset.univ.filter (fun j => i ≤ j)
  have he (j : K) (hj : j ∈ s) :
      Finset.univ.filter (fun k => j ≤ k) = s.filter (fun k => j ≤ k) := by
    have hij := (Finset.mem_filter.mp hj).2
    ext k
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨hij.trans h, h⟩, And.right⟩
  have ht : (∑ j ∈ s, m j * boost m j) =
      ∑ j ∈ s, m j * ∏ k ∈ s.filter (fun k => j ≤ k), (1 + 8 * m k) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [boost, he j hj]
  change 4 * (∑ j ∈ s, m j * boost m j) ≤ _
  rw [ht]
  exact sum_tail hm hs s

theorem sum_boost_le (hm : 0 ≤ m) (hs : ∀ j, m j ≤ 1 / 8) (hT : ∑ j, m j ≤ T)
    (hη : 0 ≤ η) (he : η * T * Real.exp (8 * T) ≤ 1 / 4) (i : K) :
    (∑ j, ((if i ≤ j then 1 else η) * m j) * boost m j) ≤ (1 / 2) * boost m i := by
  calc
    _ ≤ ∑ j, ((if i ≤ j then m j * boost m j else 0) + η * m j * Real.exp (8 * T)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hn : 0 ≤ η * m j := mul_nonneg hη (hm j)
      split
      · rw [one_mul]
        exact le_add_of_nonneg_right (mul_nonneg hn (Real.exp_pos _).le)
      · rw [zero_add]
        exact mul_le_mul_of_nonneg_left (boost_le hm hT j) hn
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.mul_sum]
      have herr := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hη)
        (Real.exp_pos (8 * T)).le).trans he
      linarith only [tail_boost_le hm hs i, herr, one_le_boost hm i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Shell
