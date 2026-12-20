module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a deterministic segment with small score increment by
telescoping over equal integer lengths, center-kernel/rigid.md, lines 85–90,
and center-kernel/durable.md, lines 128–138. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter

theorem eventually_segment {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, ∀ s : ℕ → ℝ, (∀ j, 0 ≤ s j) →
      (∀ j ≤ L/4, L/8 ≤ j → s j ≤ 2) → ∃ a b : ℕ,
        L/8 ≤ a ∧ a ≤ b ∧ b ≤ L/4 ∧ c * L ≤ ((b-a:ℕ):ℝ) ∧ s b - s a ≤ η := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2/η)
  have hp : 0 < K := Nat.cast_pos.mp (lt_trans (by positivity) hK)
  let M := 8*K
  have hM : 0 < M := by unfold M; positivity
  refine ⟨1 / ((2*M:ℕ):ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*M)] with L hL s hs hu
  let m := L / M
  have hm : L ≤ m * (2*M) := by
    rw [show m * (2*M) = 2 * (M * m) by ring]
    have he : L % M + M * m = L := Nat.mod_add_div L M
    have := Nat.mod_lt L hM
    omega
  have hk : 8 * (K * m) ≤ L := by
    rw [← mul_assoc]
    exact Nat.mul_div_le L M
  let p (j : ℕ) := L/8 + j*m
  have hlow (j) : L/8 ≤ p j := Nat.le_add_right _ _
  have hhigh (j) (hj : j ≤ K) : p j ≤ L/4 := by
    have := Nat.mul_le_mul_right m hj
    unfold p
    omega
  have he : ∃ j ∈ Finset.range K, s (p (j+1)) - s (p j) ≤ η := by
    by_contra! hn
    have hsum := Finset.sum_le_sum (fun j hj => (hn j hj).le)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun j => s (p j))] at hsum
    exact (not_le.mpr ((div_lt_iff₀ hη).mp hK)) (hsum.trans
      ((sub_le_self _ (hs _)).trans (hu _ (hhigh K le_rfl) (hlow K))))
  obtain ⟨j, hj, hj'⟩ := he
  have hstep : p (j+1) = p j + m := by simp only [p, Nat.succ_mul, add_assoc]
  refine ⟨p j, p (j+1), hlow j, by rw [hstep]; exact Nat.le_add_right _ _,
    hhigh _ (Finset.mem_range.mp hj), ?_, hj'⟩
  rw [hstep, Nat.add_sub_cancel_left, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  exact_mod_cast hm

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
