module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Series
public import Mathlib.Analysis.Normed.Group.Tannery

/-! An exponential majorant on every fixed finite graph.
It is uniform over the numbers of unused clones at all sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Filter NormedSpace
open scoped Topology ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

def actionSize (J : I → I → ℝ) (h : I → ℂ) :=
  ((∑ i, ‖h i‖) + ∑ i, ‖h i‖) + ∑ i, ∑ j, |J i j|

omit [DecidableEq I] in
theorem size_nonneg (J : I → I → ℝ) (h : I → ℂ) :
    0 ≤ actionSize J h := by unfold actionSize; positivity

omit [DecidableEq I] in
theorem size_continuous :
    Continuous (fun u : (I → I → ℝ) × (I → ℂ) => actionSize u.1 u.2) := by
  unfold actionSize
  fun_prop

variable {f : Terms I} {B : ℝ} {J : I → I → ℝ} {h : I → ℂ}

theorem move_norm (hf : ∀ p q, ‖f p q‖ ≤ B) (J : I → I → ℝ) (h : I → ℂ) (p q : I → ℕ) :
    ‖move J h f p q‖ ≤ actionSize J h * B := by
  rw [move,actionSize,add_mul,add_mul]
  simp only [Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))
  · intro i _
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hf ..) (norm_nonneg _)
  · intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf ..) (norm_nonneg _)
  intro i _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf ..) (abs_nonneg _)

theorem series_norm (hf : ∀ p q, ‖f p q‖ ≤ 1) (hb : actionSize J h ≤ B)
    (p q : I → ℕ) (k : ℕ) :
    ‖series J h f k p q‖ ≤ B^k := by
  induction k generalizing p q with
  | zero => rw [series,pow_zero]; exact hf p q
  | succ k ih =>
    rw [series,pow_succ']
    exact (move_norm ih J h p q).trans (mul_le_mul_of_nonneg_right hb
      (pow_nonneg ((size_nonneg J h).trans hb) _))

theorem term_norm (hf : ∀ p q, ‖f p q‖ ≤ 1) (hb : actionSize J h ≤ B)
    (p q : I → ℕ) (k : ℕ) :
    ‖(k.factorial:ℂ)⁻¹ * series J h f k p q‖ ≤ B^k/k.factorial := by
  rw [norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (series_norm hf hb p q k) (by positivity)

omit [DecidableEq I] in
theorem seed_bound {m : ℕ} (hm : 0 < m) {n : I → ℕ} (hn : ∀ i, n i ≤ m) (p q : I → ℕ) :
    ‖seed m n p q‖ ≤ 1 := by
  rw [seed]
  split
  · rw [Complex.norm_real,Real.norm_of_nonneg (falling_nonneg _ _ _)]
    exact falling_le hm hn q
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
