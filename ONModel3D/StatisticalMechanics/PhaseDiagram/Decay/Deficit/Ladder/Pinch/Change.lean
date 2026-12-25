module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Phase
import Mathlib.Algebra.Order.Star.Real

/-! The error left after the gain times a frozen table has been subtracted from the replies.
The square norm uses the change of the original table during one phase, the difference at the
start of the phase and the replies to the drift. See positive/pinch.md (7), (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V C n : Type} [Fintype V] [Fintype C] [DecidableEq C] [Fintype n] [DecidableEq n]
  {K m N : ℕ}

/-- Replies with a row multiplier, before the end of the column and the stopping time. -/
def answers (τ : ℕ) (θ : Fin K → ℝ) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (R : Fin K → C → ℝ) : Matrix (Fin K) n ℝ :=
  Matrix.of fun k a => if k.val < e a ∧ k.val < τ then c a * (θ k * R k (p a)) else 0

omit [Fintype n] [DecidableEq n] in
theorem change_phase (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ) (hs : Sweep step start)
    (hN : ∀ x u, (step (x,u)).val < start x u + N) {w : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, w k ^ 2 ≤ l / m) (τ : ℕ) (B : ℕ → Matrix V C ℝ) :
    norm 2 (Matrix.of fun k y => if k.val < τ then
      w k * (B k.val (step.symm k).1 y -
        B (start (step.symm k).1 (step.symm k).2) (step.symm k).1 y) else 0) ≤
      √(l / m * (N^2 * ∑ j ∈ range τ, ∑ x, ∑ y, (B (j+1) x y - B j x y)^2)) := by
  let κ (k : ℕ) := (B k).submatrix (Prod.fst : V × Unit → V) id
  let P : Fin K × Unit → Prop := fun q => q.1.val < τ
  let _ : DecidablePred P := fun q => inferInstanceAs (Decidable (q.1.val < τ))
  have h1 := change_le step start hs.before hN hl hw κ (fun _ => K) P (τ := τ) fun _ h => h.le
  let M : Matrix (Fin K) C ℝ := Matrix.of fun k y => if k.val < τ then
    w k * (B k.val (step.symm k).1 y -
      B (start (step.symm k).1 (step.symm k).2) (step.symm k).1 y) else 0
  have h2 : rowsAt step w κ (fun _ => K) P - rowsStart step start w κ (fun _ => K) P =
      M.submatrix (Equiv.prodPUnit (Fin K)) id := by
    ext q y
    simp only [rowsAt, rowsStart, Matrix.sub_apply, κ, M, P, of_apply, submatrix_apply, id,
      Equiv.prodPUnit_apply, Fin.isLt, dite_true, Fin.eta, true_and]
    split_ifs <;> ring
  rw [h2, Insert.norm_rows] at h1
  simp only [κ, Fintype.sum_prod_type, submatrix_apply, univ_unique, sum_singleton, id] at h1
  exact Real.le_sqrt_of_sq_le h1

omit [Fintype V] in
theorem norm_lift_masked {A : Matrix (Fin K) C ℝ} {B : Matrix (Fin K) n ℝ}
    (c : n → ℝ) (p : n → C) (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1)
    (h : ∀ k a, |B k a| ≤ |c a * A k (p a)|) : norm 2 B ≤ norm 2 A :=
  (norm_two_le (N := Matrix.of fun k a => c a * A k (p a)) h).trans
    (norm_lift_le (by norm_num) A c p hc)

/-- A square-summable error when the replies are compared with a candidate frozen family
`T`, using the true frozen family `F` at the start of each phase. -/
theorem answers_sub (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ) (hs : Sweep step start)
    (hN : ∀ x u, (step (x,u)).val < start x u + N) {θ γ : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, (θ k * γ k) ^ 2 ≤ l / m) (hθ : ∀ k, |θ k| ≤ 2) (τ : ℕ)
    (e : n → ℕ) (c : n → ℝ) (p : n → C) (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1)
    (R δ : Fin K → C → ℝ) (B : ℕ → Matrix V C ℝ)
    (hR : ∀ k y, R k y = γ k * B k.val (step.symm k).1 y + δ k y)
    (F T : Fin m → Matrix V C ℝ) (hF : ∀ x u a, (step (x,u)).val < e a → (step (x,u)).val < τ →
      F u x (p a) = B (start x u) x (p a)) (I : C → Prop) :
    norm 2 (keep (fun _ a => I (p a)) (answers τ θ e c p R -
      phaseRows step (fun k => θ k * γ k) τ e c p T)) ≤
      √l * root (fun u => norm 2 (keep (fun _ y => I y) (F u - T u))) +
        (√(l / m * (N^2 * ∑ j ∈ range τ, ∑ x, ∑ y, (B (j+1) x y - B j x y)^2)) +
          2 * norm 2 (keep (fun k y => I y ∧ k.val < τ) (Matrix.of δ))) := by
  classical
  let D : Matrix (Fin K) C ℝ := Matrix.of fun k y => if k.val < τ then
    θ k * γ k * (B k.val (step.symm k).1 y -
      B (start (step.symm k).1 (step.symm k).2) (step.symm k).1 y) else 0
  let E : Matrix (Fin K) n ℝ := keep (fun _ a => I (p a))
    (Matrix.of fun k a => if k.val < e a then c a * D k (p a) else 0)
  let A := keep (fun (_ : Fin K) a => I (p a)) (answers τ θ e c p δ)
  have hE : norm 2 E ≤ norm 2 D := by
    refine norm_lift_masked c p hc fun k a => ?_
    simp only [E, keep, of_apply]
    split_ifs <;> first | exact le_rfl | rw [abs_zero]; exact abs_nonneg _
  have hA : norm 2 A ≤ 2 * norm 2 (keep (fun k y => I y ∧ k.val < τ) (Matrix.of δ)) := by
    have h1 := Schatten.norm_smul (p := 2) (by norm_num) (2:ℝ)
      (keep (fun k y => I y ∧ k.val < τ) (Matrix.of δ))
    rw [abs_two] at h1
    rw [← h1]
    refine norm_lift_masked c p hc fun k a => ?_
    simp only [A, answers, keep, of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h2 : I (p a)
    · by_cases h3 : k.val < e a ∧ k.val < τ
      · simp only [h2, h3, and_self, ite_true, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hθ k) (abs_nonneg _)) (abs_nonneg _)
      · rw [ite_eq_left h2, ite_eq_right h3, abs_zero]; exact abs_nonneg _
    · rw [ite_eq_right h2, abs_zero]; exact abs_nonneg _
  have h1 : keep (fun _ a => I (p a)) (answers τ θ e c p R -
      phaseRows step (fun k => θ k * γ k) τ e c p T) =
      phaseRows step (fun k => θ k * γ k) τ e c p (fun u => keep (fun _ y => I y) (F u - T u)) +
        (E + A) := by
    ext k a
    obtain ⟨⟨x,u⟩,rfl⟩ := step.surjective k
    simp only [A, E, D, keep, of_apply, Matrix.sub_apply, Matrix.add_apply, answers, phaseRows, hR,
      Equiv.symm_apply_apply]
    by_cases h2 : (step (x,u)).val < e a
    · by_cases h3 : (step (x,u)).val < τ
      · rw [hF x u a h2 h3]
        simp only [h2, h3, and_self, ite_true]
        split_ifs <;> ring
      · simp [h3]
    · simp [h2]
  rw [h1]
  have hp : (1:ℝ) < 2 := by norm_num
  exact (Schatten.norm_add_le hp _ _).trans (add_le_add
    (phaseRows_two step hl hw τ e c p hc _) ((Schatten.norm_add_le hp E A).trans (add_le_add
      (hE.trans (change_phase step start hs hN hl hw τ B)) hA)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
