module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contract the antisymmetric two-copy estimate with a common
independent reference. The bound on the reference is needed only in
the second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

open Finset PowerSeries

variable {Ω : Type*} {s : Finset Ω} {q : Ω → ℝ}
    {k : ℕ} {r P δ : ℝ} {f g p : Ω → Direction}

def pair (s : Finset Ω) (q : Ω → ℝ) (p f : Ω → Direction) : Direction :=
  ∑ x ∈ s, C (q x) * (p x * f x)

def wedge (f g : Ω → Direction) (x y : Ω) : Direction :=
  f x * g y - g x * f y

theorem contract (s : Finset Ω) (q : Ω → ℝ) (p f g : Ω → Direction) (x : Ω) :
    f x * pair s q p g - g x * pair s q p f =
      ∑ y ∈ s, C (q y) * (p y * wedge f g x y) := by
  rw [pair, pair, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by unfold wedge; ring

theorem weighted_square (hq : ∀ x ∈ s, 0 ≤ q x) (u v : Ω → ℝ) :
    (∑ x ∈ s, q x * (u x * v x))^2 ≤
      (∑ x ∈ s, q x * u x ^ 2) * ∑ x ∈ s, q x * v x ^ 2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x hx => mul_nonneg (hq x hx) (sq_nonneg _))
    (fun x hx => mul_nonneg (hq x hx) (sq_nonneg _)) (fun _ _ => by ring_nf; exact le_rfl)

theorem square (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∑ x ∈ s, q x ≤ 1) (u : Ω → ℝ) :
    (∑ x ∈ s, q x * u x)^2 ≤ ∑ x ∈ s, q x * u x ^ 2 := by
  have h := weighted_square hq (fun _ => 1) u
  simp only [one_mul, one_pow, mul_one] at h
  exact h.trans (mul_le_of_le_one_left (sum_nonneg fun x hx =>
    mul_nonneg (hq x hx) (sq_nonneg _)) hm)

theorem fourth (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∑ x ∈ s, q x ≤ 1) (u : Ω → ℝ) :
    (∑ x ∈ s, q x * u x)^4 ≤ ∑ x ∈ s, q x * u x ^ 4 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (square hq hm u) 2
  simpa only [← pow_mul, show (2:ℕ)*2 = 4 by decide] using
    h.trans (square hq hm (fun x => u x ^ 2))

/-- The two copies are integrated under separate copies of the real
marginal. Only the marked reference density p depends on the second
copy in the contraction. -/
theorem wedge_bound (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∑ x ∈ s, q x ≤ 1)
    (hp : ∑ y ∈ s, q y * testNorm k r (p y)^2 ≤ P^2)
    (he : ∑ x ∈ s, q x * (∑ y ∈ s, q y * testNorm k r (wedge f g x y)^8) ≤ δ^8) :
    ∑ x ∈ s, q x * testNorm k r (f x * pair s q p g - g x * pair s q p f)^8 ≤
      (P * δ)^8 := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm (P^8), contract]
  refine mul_le_mul_of_nonneg_left ?_ (hq x hx)
  let E := fun y => testNorm k r (wedge f g x y)
  have h₁ : testNorm k r (∑ y ∈ s, C (q y) * (p y * wedge f g x y)) ≤
      ∑ y ∈ s, q y * (testNorm k r (p y) * E y) := by
    refine (map_sum_le_sum _ _ _).trans (sum_le_sum fun y hy => ?_)
    rw [test_scale, abs_of_nonneg (hq y hy)]
    exact mul_le_mul_of_nonneg_left (map_mul_le_mul _ _ _) (hq y hy)
  have h₂ := (pow_le_pow_left₀ (apply_nonneg _ _) h₁ 2).trans
    ((weighted_square hq _ E).trans (mul_le_mul_of_nonneg_right hp
      (sum_nonneg fun y hy => mul_nonneg (hq y hy) (sq_nonneg _))))
  have h₃ := pow_le_pow_left₀ (sq_nonneg _) h₂ 4
  rw [mul_pow] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (fourth hq hm (fun y => E y ^ 2))
    (by positivity))
  simpa only [E, ← pow_mul, show (2:ℕ)*4 = 8 by decide] using h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
