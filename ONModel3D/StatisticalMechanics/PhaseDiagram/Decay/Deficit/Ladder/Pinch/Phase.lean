module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Rest
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Rows
import Mathlib.Algebra.Order.Star.Real

/-! Rows taken at the start of a phase, with a separate end and weight on each column.
Keeping the whole phase in the static term leaves the within-phase error in the square-summable
part of the split in positive/pinch.md (6)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V C n : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype n]
  [DecidableEq n] {K m : ℕ}

/-- One row of each frozen matrix for each observed site, before the end of the column and
the stopping time. The multiplier contains the gain at the observed site. -/
def phaseRows (step : V × Fin m ≃ Fin K) (w : Fin K → ℝ) (τ : ℕ) (e : n → ℕ) (c : n → ℝ)
    (p : n → C) (T : Fin m → Matrix V C ℝ) : Matrix (Fin K) n ℝ :=
  Matrix.of fun k a => if k.val < e a ∧ k.val < τ then
    c a * (w k * T (step.symm k).2 (step.symm k).1 (p a)) else 0

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype n] [DecidableEq n] in
theorem keep_phaseRows (step : V × Fin m ≃ Fin K) (w : Fin K → ℝ) (τ : ℕ) (e : n → ℕ) (c : n → ℝ)
    (p : n → C) (T : Fin m → Matrix V C ℝ) (P : V → C → Prop) :
    keep (fun k a => P (step.symm k).1 (p a)) (phaseRows step w τ e c p T) =
      phaseRows step w τ e c p (fun u => keep P (T u)) := by
  ext k a
  simp only [keep, phaseRows, of_apply]
  split_ifs <;> simp

omit [DecidableEq V] in
theorem phaseRows_four (step : V × Fin m ≃ Fin K) {w : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, w k ^ 2 ≤ l / m) (τ : ℕ) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) (T : Fin m → Matrix V C ℝ) :
    norm 4 (phaseRows step w τ e c p T) ≤ √2 * √l * root (fun u => norm 4 (T u)) := by
  let B : Matrix (Fin K) C ℝ := Matrix.of fun k x => w k * T (step.symm k).2 (step.symm k).1 x
  have hB : norm 4 B ≤ √l * root fun u => norm 4 (T u) := by
    have h1 := norm_rowsOf_sq (Z := Unit) step hl hw fun u => (T u).submatrix Prod.fst id
    have h2 : rowsOf step w (fun u => (T u).submatrix (Prod.fst : V × Unit → V) id) =
        B.submatrix (Equiv.prodPUnit _) id := rfl
    have h3 (u : Fin m) : norm 4 ((T u).submatrix (Prod.fst : V × Unit → V) id) = norm 4 (T u) :=
      Insert.norm_rows (Equiv.prodPUnit V) (T u) 4
    rw [h2, Insert.norm_rows] at h1
    simp only [h3] at h1
    rw [root, ← Real.sqrt_mul hl]
    exact Real.le_sqrt_of_sq_le h1
  let r : Fin K → n → Prop := fun k a => k.val < e a ∧ k.val < τ
  have hr : Nested r := by
    intro k k' a a' h h'
    simp only [r] at *
    omega
  have h : phaseRows step w τ e c p T = mask r (Matrix.of fun k a => c a * B k (p a)) := by
    ext k a
    by_cases h : r k a
    · rw [mask_of_pos _ h]
      exact ite_eq_left h
    · rw [mask_of_neg _ h]
      exact ite_eq_right h
  rw [h, mul_assoc]
  exact (norm_four_mask_le hr _).trans (mul_le_mul_of_nonneg_left
    ((norm_lift_le (by norm_num) B c p hc).trans hB) (Real.sqrt_nonneg _))

omit [DecidableEq V] in
theorem phaseRows_two (step : V × Fin m ≃ Fin K) {w : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, w k ^ 2 ≤ l / m) (τ : ℕ) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) (T : Fin m → Matrix V C ℝ) :
    norm 2 (phaseRows step w τ e c p T) ≤ √l * root (fun u => norm 2 (T u)) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (root_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt hl, root_sq, norm_two_sq, ← Equiv.sum_comp step, Fintype.sum_prod_type,
    sum_comm]
  simp only [norm_two_sq]
  rw [← mul_div_assoc, mul_div_right_comm, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  have h0 : 0 ≤ l / m := div_nonneg hl (Nat.cast_nonneg _)
  refine sum_le_sum fun x _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_lift_le hc (f := fun y => T u x y ^ 2)
    fun y => sq_nonneg _) h0)
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [phaseRows, of_apply, Equiv.symm_apply_apply]
  split_ifs
  · exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (hw (step (x,u))) (mul_nonneg (sq_nonneg (c a)) (sq_nonneg _)))
  · rw [zero_pow two_ne_zero]; positivity

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
