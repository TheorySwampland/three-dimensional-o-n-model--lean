module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic.Linarith

/-! Bounded convex sequences of real numbers. They decrease, and a late
increment is at most an earlier value divided by the number of steps. For a
quadratic family of such sequences the mixed coefficients obey the
Cauchy–Schwarz inequality, also after taking increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

variable {a b m : ℕ → ℝ} {B : ℝ}

theorem increment_le (hc : ∀ n, 0 ≤ a n - 2 * a (n+1) + a (n+2)) {i j : ℕ} (h : i ≤ j) :
    a j - a (j+1) ≤ a i - a (i+1) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := hc j
    linarith only [this, ih]

theorem antitone_of_convex (hB : ∀ n, |a n| ≤ B) (hc : ∀ n, 0 ≤ a n - 2 * a (n+1) + a (n+2)) :
    Antitone a := by
  refine antitone_nat_of_succ_le fun n => ?_
  by_contra hn
  have hp : 0 < a (n+1) - a n := by linarith only [not_le.mp hn]
  have hg (k : ℕ) : a n + k * (a (n+1) - a n) ≤ a (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := increment_le hc (Nat.le_add_right n k)
      push_cast
      rw [← Nat.add_assoc]
      linarith only [ih, h1]
  obtain ⟨k,hk⟩ := exists_nat_gt ((2 * B) / (a (n+1) - a n))
  have h1 := (div_lt_iff₀ hp).mp hk
  have h2 := hg k
  have h3 := (abs_le.mp (hB (n+k))).2
  have h4 := (abs_le.mp (hB n)).1
  linarith only [h1, h2, h3, h4]

/-- A late increment is an average of earlier ones. -/
theorem mul_increment_le (hn : ∀ n, 0 ≤ a n) (hc : ∀ n, 0 ≤ a n - 2 * a (n+1) + a (n+2))
    (i k : ℕ) : (k + 1) * (a (i+k) - a (i+k+1)) ≤ a i := by
  have h (j : ℕ) : j * (a (i+j) - a (i+j+1)) ≤ a i - a (i+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hc (i+j)
      have h2 := mul_nonneg (show (0:ℝ) ≤ j by positivity) h1
      rw [← Nat.add_assoc i j 1]
      push_cast
      linarith only [ih, h2, h1]
  have := h k
  linarith only [this, hn (i+k+1)]

theorem sq_le_of_form {p q r : ℝ} (h : ∀ s t : ℝ, 0 ≤ s^2 * p + 2 * (s * t) * q + t^2 * r) :
    q^2 ≤ p * r := by
  have h1 : ∀ x : ℝ, 0 ≤ p * (x * x) + (2 * q) * x + r := fun x => by
    have := h x 1
    linarith only [this]
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  linarith only [h2]

/-- Bounds for the mixed coefficients of a convex quadratic family. -/
theorem mixed_bound (hB : ∀ s t : ℝ, ∃ B : ℝ, ∀ n, |s^2 * a n + 2 * (s * t) * m n + t^2 * b n| ≤ B)
    (h0 : ∀ s t n, 0 ≤ s^2 * a n + 2 * (s * t) * m n + t^2 * b n)
    (hc : ∀ s t n, 0 ≤ (s^2 * a n + 2 * (s * t) * m n + t^2 * b n) -
      2 * (s^2 * a (n+1) + 2 * (s * t) * m (n+1) + t^2 * b (n+1)) +
        (s^2 * a (n+2) + 2 * (s * t) * m (n+2) + t^2 * b (n+2))) (n : ℕ) :
    m n ^ 2 ≤ a n * b n ∧
      (m n - m (n+1))^2 ≤ (a n - a (n+1)) * (b n - b (n+1)) := by
  refine ⟨sq_le_of_form fun s t => h0 s t n, sq_le_of_form fun s t => ?_⟩
  obtain ⟨B,hB⟩ := hB s t
  have h := antitone_of_convex (a := fun n => s^2 * a n + 2 * (s * t) * m n + t^2 * b n)
    hB (hc s t) (Nat.le_succ n)
  simp only at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
