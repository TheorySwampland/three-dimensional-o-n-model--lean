module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Channel

/-! The two outer allocations occur once each. The middle allocation
has weight one or two according to the chosen endpoint. The same three
errors therefore give a bound for either orientation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

private theorem combine_error (e : Bool) (v : ℝ × ℝ) {x y z ε : ℝ}
    (hx : |x| ≤ ε) (hy : |y| ≤ ε) (hz : |z| ≤ ε) :
    |v.1 * (x + y) + weight e * v.2 * z| ≤ 2 * size v * ε := by
  have hw : |weight e| ≤ 2 := by cases e <;> norm_num [weight]
  have hxy := (abs_add_le x y).trans (add_le_add hx hy)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hxy (abs_nonneg v.1))
    (mul_le_mul (mul_le_mul_of_nonneg_right hw (abs_nonneg v.2)) hz
      (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _)))).trans_eq ?_
  unfold size
  ring

theorem combine_step {k : ℕ} {e : Bool} {α t ε : ℝ} {F G : ℕ → ℕ → ℝ}
    (h₁ : |F (k+2) k - (G (k+2) k + t * (last e α * G (k+1) (k+1)))| ≤ ε)
    (h₂ : |F k (k+2) - (G k (k+2) + t * (last e α * G (k+1) (k+1)))| ≤ ε)
    (h₃ : |F (k+1) (k+1) - (G (k+1) (k+1) +
      t * (middle e α * G k (k+2) + middle e α * G (k+2) k))| ≤ ε)
    (v : ℝ × ℝ) :
    |combine e k v F - combine e k (advance e α t v) G| ≤ 2 * size v * ε := by
  refine le_trans (le_of_eq ?_) (combine_error e v h₁ h₂ h₃)
  congr 1
  cases e <;> simp [combine, advance, Terminal.Matrix.step, xRate, yRate, last, middle, weight] <;>
    ring

theorem mean_combine (B : Finset ℝ) (e : Bool) (k : ℕ) (v : ℝ × ℝ)
    (f : ℝ → ℕ → ℕ → ℝ) :
    Lower.mean B (fun r => combine e k v (f r)) =
      combine e k v (fun i j => Lower.mean B (fun r => f r i j)) := by
  simp only [combine, Lower.mean, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
