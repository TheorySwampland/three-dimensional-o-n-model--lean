module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Split
import Mathlib.Algebra.Order.Star.Real

/-! Fourth sums of the static matrices. The observation rows can be divided into cells of
sites, then further divided into groups of phases. The gain from the latter is uniform in the
number of phases. See positive/pinch.md (6), including the last paragraph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V C n α β : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype n]
  [DecidableEq n] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {K m : ℕ}

omit [DecidableEq V] [DecidableEq α] in
/-- Fourth sum in any collection of restrictions of the two sides of the frozen matrix. -/
theorem phaseRows_quad (step : V × Fin m ≃ Fin K) {w : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, w k ^ 2 ≤ l / m) (τ : ℕ) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) (T : Fin m → Matrix V C ℝ) (P : α → V → C → Prop) :
    quad (fun t => norm 4 (keep (fun k a => P t (step.symm k).1 (p a))
      (phaseRows step w τ e c p T))) ≤
      √2 * √l * quad (fun t => root fun u => norm 4 (keep (P t) (T u))) := by
  rw [← quad_smul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine quad_mono (fun _ => norm_nonneg 4 _) fun t => ?_
  rw [keep_phaseRows]
  exact phaseRows_four step hl hw τ e c p hc _

omit [Fintype β] [Fintype α] [DecidableEq V] in
theorem phaseRows_part (step : V × Fin m ≃ Fin K) {w : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, w k ^ 2 ≤ l / m) (τ : ℕ) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) (T : Fin m → Matrix V C ℝ)
    (f : V → α) (g : Fin m → β) (t : α) (b : β) :
    norm 4 (rowPart (fun k => (f (step.symm k).1, g (step.symm k).2)) (t,b)
      (phaseRows step w τ e c p T)) ^ 4 ≤
    (√2 * √l)^4 * (#{u | g u = b} * (∑ u with g u = b, norm 4 (rowPart f t (T u)) ^ 4) / m^2) := by
  let U : Fin m → Matrix V C ℝ := fun u => if g u = b then rowPart f t (T u) else 0
  have h1 : rowPart (fun k => (f (step.symm k).1, g (step.symm k).2)) (t,b)
      (phaseRows step w τ e c p T) = phaseRows step w τ e c p U := by
    ext k a
    simp only [rowPart_apply, Prod.mk.injEq, phaseRows, of_apply, U]
    by_cases h : g (step.symm k).2 = b
    · simp only [h, and_true, ite_true, rowPart_apply]
      split_ifs <;> simp
    · simp [h]
  rw [h1]
  refine (pow_le_pow_left₀ (norm_nonneg 4 _) (phaseRows_four step hl hw τ e c p hc U) 4).trans ?_
  rw [mul_pow (√2 * √l)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∑ u, norm 4 (U u) ^ 2 = ∑ u with g u = b, norm 4 (rowPart f t (T u)) ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    simp only [U]
    split_ifs <;> simp [Schatten.norm_zero (show (1:ℝ) < 4 by norm_num)]
  rw [show 4 = 2*2 from rfl, pow_mul, root_sq, h2, div_pow]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h3 := sum_mul_sq_le_sq_mul_sq (univ.filter fun u => g u = b) (fun _ => (1:ℝ))
    fun u => norm 4 (rowPart f t (T u)) ^ 2
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at h3
  exact h3

omit [DecidableEq V] in
/-- A partition of the sites and groups of at most `d` phases per site. -/
theorem phaseRows_sum (step : V × Fin m ≃ Fin K) {w : Fin K → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ∀ k, w k ^ 2 ≤ l / m) (τ : ℕ) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) (T : Fin m → Matrix V C ℝ)
    (f : V → α) (g : Fin m → β) {d : ℝ} (hd : ∀ b, (#{u | g u = b} : ℝ) ≤ d) :
    ∑ q, norm 4 (rowPart (fun k => (f (step.symm k).1, g (step.symm k).2)) q
      (phaseRows step w τ e c p T)) ^ 4 ≤
      (√2 * √l)^4 * (d / m * ((∑ u, ∑ t, norm 4 (rowPart f t (T u)) ^ 4) / m)) := by
  rw [Fintype.sum_prod_type, sum_comm (s := (univ : Finset (Fin m)))]
  have h1 (x : α) : ∑ b, norm 4 (rowPart (fun k => (f (step.symm k).1, g (step.symm k).2)) (x,b)
      (phaseRows step w τ e c p T)) ^ 4 ≤
      (√2 * √l)^4 * (d * (∑ u, norm 4 (rowPart f x (T u)) ^ 4) / m^2) := by
    rw [← sum_fiberwise univ g fun u => norm 4 (rowPart f x (T u)) ^ 4, mul_sum, sum_div, mul_sum]
    refine sum_le_sum fun b _ => (phaseRows_part step hl hw τ e c p hc T f g x b).trans ?_
    gcongr
    exact hd b
  refine (sum_le_sum fun t _ => h1 t).trans_eq ?_
  rw [← mul_sum, ← sum_div, ← mul_sum]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
