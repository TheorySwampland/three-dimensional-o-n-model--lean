module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Coefficient
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Local uniform summable majorants for the differentiated arrow series,
including the coordinate faces of the nonnegative orthant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset

theorem pow_diff_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    n * R ^ (n - 1) ≤ (R + 1) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    induction n with
    | zero => simp; exact hR
    | succ n ih =>
      have h := pow_le_pow_left₀ hR (le_add_of_nonneg_right zero_le_one) (n + 1)
      rw [Nat.cast_succ, pow_succ (R + 1) (n+1)]
      rw [pow_succ R n] at h ⊢
      linarith only [h, mul_le_mul_of_nonneg_right ih hR]

theorem pow_second_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) * R ^ (n - 1 - 1) ≤ (R + 2) ^ n := by
  rw [mul_assoc, show R + 2 = R + 1 + 1 by ring]
  exact (mul_le_mul_of_nonneg_left (pow_diff_le hR (n-1)) (Nat.cast_nonneg n)).trans
    (pow_diff_le (by positivity) n)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {D R : ℝ} {w : V → ℝ}

omit [DecidableEq V] in
theorem abs_apply_le (hw : ‖w‖ ≤ R) (i : V) : |w i| ≤ R := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm w i).trans hw

theorem abs_rest_le (h : Network u v J D) (t : E → ℝ) (hw : ‖w‖ ≤ R) (i : V) (m : Flow E) :
    |rest u v J t w i m| ≤ rest u v J t (fun _ => R) i m := by
  rw [rest, rest, abs_mul, abs_of_nonneg (atom_nonneg h t m), abs_prod]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_)
    (atom_nonneg h t m)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le hw j) _

theorem norm_diff_le (h : Network u v J D) (t : E → ℝ) (hw : ‖w‖ ≤ R) (i : V) (m : Flow E) :
    ‖diff u v J t w i m‖ ≤ term u v J t (fun _ => R + 1) m := by
  have hR := (norm_nonneg w).trans hw
  rw [Real.norm_eq_abs, diff, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (count u v m i)), abs_pow,
    mul_assoc, term_eq _ _ _ _ _ i]
  refine mul_le_mul (abs_rest_le h t (hw.trans (le_add_of_nonneg_right zero_le_one)) i m)
    ?_ (by positivity) (rest_nonneg h t (fun _ => by change 0 ≤ R + 1; positivity) _ _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le hw i) _)
    (Nat.cast_nonneg _)).trans (pow_diff_le hR _)

theorem summable_diff (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) (i : V) :
    Summable (diff u v J t w i) :=
  (hasSum_term u v J t (w := fun _ => ‖w‖ + 1)
    (fun _ => add_nonneg (norm_nonneg _) zero_le_one)).summable.of_norm_bounded
      (norm_diff_le h t le_rfl i)

theorem summable_rest (u v : E → V) (J t : E → ℝ) (hw : 0 ≤ w) (i : V) :
    Summable (rest u v J t w i) := by
  have h := (hasSum_term u v J t (update_nonneg hw i zero_le_one)).summable
  exact h.congr fun m => by rw [term_update, one_pow, mul_one]

theorem continuous_rest (u v : E → V) (J t : E → ℝ) (i : V) (m : Flow E) :
    Continuous fun w => rest u v J t w i m :=
  continuous_const.mul (continuous_finsetProd _ fun j _ => (continuous_apply j).pow _)

theorem continuous_diff (u v : E → V) (J t : E → ℝ) (i : V) (m : Flow E) :
    Continuous fun w => diff u v J t w i m :=
  ((continuous_rest u v J t i m).mul continuous_const).mul ((continuous_apply i).pow _)

omit [DecidableEq V] in
theorem continuous_series {A : Type*} {f : A → (V → ℝ) → ℝ} (hc : ∀ m, Continuous (f m))
    (hb : ∀ R : ℝ, 0 ≤ R → ∃ b : A → ℝ, Summable b ∧
      ∀ m w, ‖w‖ ≤ R → ‖f m w‖ ≤ b m) :
    Continuous fun w => ∑' m, f m w := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨b, hs, hm⟩ := hb (‖w‖ + 1) (by positivity)
  have hx : w ∈ {x : V → ℝ | ‖x‖ < ‖w‖ + 1} := lt_add_of_pos_right ‖w‖ zero_lt_one
  exact (continuousOn_tsum (f := f) (fun m => (hc m).continuousOn) hs
    (fun m x h => hm m x (le_of_lt h))).continuousAt
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
