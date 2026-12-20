module

public import ONModel3D.StatisticalMechanics.Directional.Charge
import Mathlib.Tactic.Linarith

/-! Averaging the single-site and window log-density costs of
ising-ii/random.md, lines 110–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

theorem toll_mean (hb : 0 ≤ β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (x : SpinConfiguration N) (B : Finset Site) (i : Site) (z : M.Record),
        avg (M.draw x) B z (M.toll B i) ≤ C * Real.exp (-c * (depth B i : ℝ)) := by
  obtain ⟨C, c, hC, hc, h⟩ := M.price_mean hb
  let A := Real.exp (2 * (12 * β)) * (C * 6)
  have hA : 0 < A := by unfold A; positivity
  have hd : 0 ≤ 2 * (12 * β) := by positivity
  refine ⟨(A + 2 * (12 * β)) * Real.exp c, c, by positivity, hc, ?_⟩
  intro x B i z
  rw [mul_assoc, ← Real.exp_add]
  by_cases hi : adjacent i ⊆ B
  · have hs : (∑ j ∈ adjacent i, Real.exp (-c * (depth B j : ℝ))) ≤
        6 * Real.exp (c + -c * (depth B i : ℝ)) := by
      calc
        _ ≤ ∑ _j ∈ adjacent i, Real.exp (c + -c * (depth B i : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr ?_
          have hji := depth_triangle B i j
          rw [steps_adjacent hj] at hji
          have he : (depth B i : ℝ) ≤ 1 + (depth B j : ℝ) := by exact_mod_cast hji
          linarith only [mul_le_mul_of_nonneg_left he hc.le]
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_adjacent i) (Real.exp_pos _).le
    unfold toll
    simp only [ite_eq_left hi]
    rw [avg_scale]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (Real.exp_pos _).le)
    unfold A
    rw [mul_assoc, mul_assoc C]
    exact mul_le_mul_of_nonneg_left
      ((h x B (adjacent i) z).trans (mul_le_mul_of_nonneg_left hs hC.le)) (Real.exp_pos _).le
  · obtain ⟨j, hj, ho⟩ := Finset.not_subset.mp hi
    have he : (depth B i : ℝ) ≤ 1 := by
      exact_mod_cast (depth_le i ho).trans_eq (steps_adjacent hj)
    unfold toll
    simp only [ite_eq_right hi]
    rw [avg_const (p := M.draw x) (fun j => M.prob_sum (x j))]
    refine (le_add_of_nonneg_left hA.le).trans (le_mul_of_one_le_right (add_nonneg hA.le hd) ?_)
    rw [Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left he hc.le]

theorem charge_mean (hb : 0 ≤ β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (x : SpinConfiguration N) (B S : Finset Site) (z : M.Record),
        avg (M.draw x) B z (M.charge B S) ≤ C * ∑ i ∈ S, Real.exp (-c * (depth B i : ℝ)) := by
  obtain ⟨C, c, hC, hc, h⟩ := M.toll_mean hb
  refine ⟨C, c, hC, hc, fun x B S z => ?_⟩
  unfold charge
  rw [avg_sum _ _ _ _ (M.toll B), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h x B i z

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
