module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget.Result

/-! Combine the averaged cost and slope estimates before summing over
observation scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense

open MeasureTheory Outer Schedule

private theorem combine {t a g n L B F : ℝ} {m : ℕ} (ht : 0 < t) (ht' : t ≤ 1)
    (hn : 0 ≤ n) (hL : 0 ≤ L) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (ha : a ≤ L * t ^ (0.40013 : ℝ) * n)
    (hg : g ≤ B * size t ^ m * t ^ (0.40014 : ℝ) * n) :
    F * size t ^ 6 * (a + g + √t * n) ≤
      F * (L + B + 1) * size t ^ (6 + m) * t ^ (0.40013 : ℝ) * n := by
  let x := t ^ (0.40013 : ℝ) * n
  have hx : 0 ≤ x := by unfold x; positivity
  have hs := size_pos t
  have hs' : x ≤ size t ^ m * x :=
    le_mul_of_one_le_left hx (one_le_pow₀ (size_one t))
  have h1 : a ≤ L * (size t ^ m * x) :=
    (ha.trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hs' hL)
  have h2 : g ≤ B * (size t ^ m * x) := by
    refine hg.trans ?_
    rw [mul_assoc (B * _), mul_assoc B]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hB
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)) hn
  have h3 : √t * n ≤ size t ^ m * x := by
    rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num : (0.40013 : ℝ) ≤ 1 / 2)) hn).trans hs'
  calc
    _ ≤ F * size t ^ 6 * ((L + B + 1) * (size t ^ m * x)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) (by positivity)
    _ = _ := by rw [pow_add]; unfold x; ring

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {P : Table N V E} {D C F t : ℝ}

theorem average (h : Network P.u P.v P.J D) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : ∀ e, |P.s e| ≤ t) (hP : P.Test C t) {B : ℝ} {m : ℕ}
    (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hg : let g := fun η =>
        Charge.budget P.u P.v P.J P.s (P.total η) 1.9999 (√t) (factor t) (level t)
      Integrable g P.γ ∧
        (∫ η, g η ∂P.γ) ≤ B * size t ^ m * t ^ (0.40014 : ℝ) * Fintype.card V) :
    Integrable (fun η => amount P F D t (P.total η)) P.γ ∧
      (∫ η, amount P F D t (P.total η) ∂P.γ) ≤
        F * (coefficient D C + B + 1) * size t ^ (6 + m) * t ^ (0.40013 : ℝ) * Fintype.card V := by
  obtain ⟨hi, hg'⟩ := hg
  have h1 := (P.int_second D t).div_const (cutoff t ^ 2)
  have h2 := h1.add hi
  have h3 := integrable_const (μ := P.γ) (√t * Fintype.card V)
  refine ⟨(h2.add h3).const_mul _, ?_⟩
  unfold amount
  erw [integral_const_mul, integral_add h2 h3, integral_add h1 hi, integral_const,
    probReal_univ, one_smul, integral_div]
  exact combine ht ht' (Nat.cast_nonneg _) (coefficient_nonneg h.nonneg hP.pos.le) hB hF
    (mean_second h ht ht' hs hP) hg'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense
end
