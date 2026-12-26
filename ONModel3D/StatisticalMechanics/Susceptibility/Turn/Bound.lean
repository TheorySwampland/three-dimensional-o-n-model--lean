module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Transverse
public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Endpoint
public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Far

/-! Bounding the far current of the wholly transverse plane by the squares
of the cross-layer two-point function, as in gap (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open PhaseDiagram.Threshold (Side Cube project project_step)
open Susceptibility.Torus (frame)
open Window (W level gradient)

variable {N : ℕ+} {D B : ℝ} {L : Side} {n : ℕ}
  (G : Torus.Data N D) {f : Cube L → ℝ}

theorem transverse_le (hf : 0 ≤ f) (x y : Cube L) :
    |corr (frame G L) f G.k G.j (x,0) (y,0)| ≤
      G.β ^ 2 * (2 * ends (fun x y => (frame G L).T f x y ^ 2) x y) := by
  have he (x : Cube L) : (frame G L).v (x,0) = x + Pi.single 0 1 :=
    congrArg (x + ·) (project_step L 0)
  have hc := abs_corr_transverse (frame G L) hf (x,0) (y,0)
  rw [he, he] at hc
  rw [sq]
  exact hc

theorem far_term_le (hf : 0 ≤ f) (hn : 0 < n) (φ : ZMod L.val → ℝ) (H : Finset (Cube L))
    (hφ : ∀ t, |φ (t+1) - φ t| ≤ B)
    (hH : ∀ x : Cube L, φ (x 0 + 1) ≠ φ (x 0) → x ∈ H ∧ x + Pi.single 0 1 ∈ H)
    (x y : Cube L) :
    (1 - W n (y 2 - x 2)) *
      (gradient φ (x,0) * gradient φ (y,0) * corr (frame G L) f G.k G.j (x,0) (y,0)) ≤
        2 * G.β ^ 2 * B ^ 2 * ends (tail ((frame G L).T f) H n) x y := by
  rw [gradient_first, gradient_first]
  have ht : 0 ≤ 2 * G.β ^ 2 * B ^ 2 * ends (tail ((frame G L).T f) H n) x y := by
    refine mul_nonneg (by positivity) ?_
    unfold ends
    exact add_nonneg (add_nonneg (add_nonneg (tail_nonneg ..) (tail_nonneg ..))
      (tail_nonneg ..)) (tail_nonneg ..)
  by_cases hx : φ (x 0 + 1) = φ (x 0)
  · rw [hx, sub_self, zero_mul, zero_mul, mul_zero]
    exact ht
  by_cases hy : n < level (y 2 - x 2)
  · rw [ends_tail_eq _ (hH x hx) hy]
    have hb : 0 ≤ B := (abs_nonneg _).trans (hφ (x 0))
    have hb' := mul_le_mul (hφ (x 0)) (hφ (y 0)) (abs_nonneg _) hb
    have hw : 0 ≤ 1 - W n (y 2 - x 2) := sub_nonneg.mpr (Window.W_le_one hn _)
    have hw' : 1 - W n (y 2 - x 2) ≤ 1 := sub_le_self _ (Window.W_nonneg hn _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_mul]
    refine (mul_le_of_le_one_left (by positivity) hw').trans ?_
    refine (mul_le_mul hb' (transverse_le G hf x y) (abs_nonneg _) (mul_nonneg hb hb)).trans_eq ?_
    ring
  rw [Window.W_one hn (le_of_not_gt hy), sub_self, zero_mul]
  exact ht

/-- Fully transverse far contribution for a spatially supported gradient. -/
theorem far_le (hf : 0 ≤ f) (hn : 0 < n) (φ : ZMod L.val → ℝ) (H : Finset (Cube L))
    (hφ : ∀ t, |φ (t+1) - φ t| ≤ B)
    (hH : ∀ x : Cube L, φ (x 0 + 1) ≠ φ (x 0) → x ∈ H ∧ x + Pi.single 0 1 ∈ H) :
    far (frame G L) f G.k G.j φ n ≤
      8 * G.β ^ 2 * B ^ 2 * ∑ x ∈ H, ∑ y : Cube L with n < level (y 2 - x 2),
        (frame G L).T f x y ^ 2 := by
  unfold far
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    far_term_le G hf hn φ H hφ hH x y).trans_eq ?_
  simp only [← Finset.mul_sum]
  rw [sum_ends, sum_tail]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
