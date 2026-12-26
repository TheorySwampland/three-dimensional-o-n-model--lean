module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Sample
import Mathlib.Tactic.Linarith

/-! Choosing coefficients simultaneously for a finite family of linear forms, with a
lower bound on the product of their absolute values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset Function

variable {ι : Type} [Fintype ι] {m n : ℕ}

def readGrid (b : ι → ℝ) (ω : ι → Fin (m + 1)) : ℝ :=
  ∑ i, ((ω i).val : ℝ) / m * b i

theorem readGrid_sub [DecidableEq ι] (b : ι → ℝ) (ω : ι → Fin (m + 1)) (i : ι)
    (j k : Fin (m + 1)) :
    readGrid b (update ω i j) - readGrid b (update ω i k) =
      ((j.val : ℝ) - k.val) / m * b i := by
  rw [readGrid, readGrid, ← sum_sub_distrib, sum_eq_single i]
  · rw [update_self, update_self, sub_div, sub_mul]
  · intro t _ ht
    rw [update_of_ne ht, update_of_ne ht, sub_self]
  · simp

theorem readGrid_le [DecidableEq ι] (hm : 0 < m) {w : ℝ} (hw : 0 < w)
    (b : ι → ℝ) (i : ι) (hb : w ≤ |b i|) (ω : ι → Fin (m + 1)) (j k : Fin (m + 1)) :
    |(j.val : ℝ) - k.val| ≤ m * (|readGrid b (update ω i j)| / w +
      |readGrid b (update ω i k)| / w) := by
  have hm' : 0 < (m : ℝ) := by positivity
  rw [← add_div, ← div_le_iff₀' hm', le_div_iff₀ hw]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  refine le_trans ?_ (abs_sub _ _)
  rw [readGrid_sub, abs_mul, abs_div, abs_of_pos hm']

theorem linear_sample (b : Fin n → ι → ℝ) (w : Fin n → ℝ) (hw : ∀ e, 0 < w e)
    (hb : ∀ e, ∃ i, w e ≤ |b e i|) :
    ∃ ξ : ι → ℝ, (∀ i, |ξ i| ≤ 1) ∧
      ∏ e, rate * w e ≤ ∏ e, |∑ i, ξ i * b e i| := by
  classical
  obtain ⟨m, hδ⟩ := exists_pow_lt_of_lt_one (pow_pos rate_pos n) (by norm_num : (1 / 2 : ℝ) < 1)
  have hm : 0 < m := by
    by_contra! hm'
    rw [Nat.eq_zero_of_le_zero hm', pow_zero] at hδ
    exact hδ.not_ge (pow_le_one₀ rate_pos.le rate_le)
  let g (e : Fin n) (ω : ι → Fin (m + 1)) := |readGrid (b e) ω| / w e
  obtain ⟨ω, hω⟩ := joint_sample hm hδ g fun e => (hb e).elim fun i hi =>
    ⟨i, readGrid_le hm (hw e) (b e) i hi⟩
  refine ⟨fun i => ((ω i).val : ℝ) / m, fun i => ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.le_of_lt_succ (ω i).isLt
  · rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    unfold g at hω
    rw [prod_div_distrib, le_div_iff₀ (prod_pos fun e _ => hw e)] at hω
    exact hω

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
