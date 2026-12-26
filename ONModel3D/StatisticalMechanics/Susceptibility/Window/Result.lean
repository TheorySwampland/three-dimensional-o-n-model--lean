module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Translate

/-! The deterministic time-window estimate with separate one- and two-mark
coefficients. These are the tests used in the polarized path expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold

variable {L : Side} {n : ℕ} {A : ℝ} {H : Finset (Cube L)} {φ : ZMod L.val → ℝ}

def legWeight (H : Finset (Cube L)) (n : ℕ) (A : ℝ) (x : Cube L) : ℝ :=
  if x ∈ H then 88*A^2 * (n : ℝ)^2 else 0

def pairWeight (H : Finset (Cube L)) (n : ℕ) (A : ℝ) (x y : Cube L) : ℝ :=
  if x ∈ H then
    if y ∈ strip H n x then 88*A^2 * (weight n (radius (y-x)))^2 else 0
  else 0

theorem weight_eq_sum (H : Finset (Cube L)) (n : ℕ) (A : ℝ) (u : Cube L → ℝ)
    (v : Cube L → Cube L → ℝ) :
    (∑ x, u x * legWeight H n A x) + ∑ x, ∑ y, v x y * pairWeight H n A x y =
    88*A^2 * ((n : ℝ)^2 * (∑ x ∈ H, u x) + ∑ x ∈ H, ∑ y ∈ strip H n x,
      v x y * (weight n (radius (y-x)))^2) := by
  have he (x : Cube L) : ∑ y, v x y * pairWeight H n A x y =
      if x ∈ H then 88*A^2 * ∑ y ∈ strip H n x, v x y * (weight n (radius (y-x)))^2
      else 0 := by
    by_cases hx : x ∈ H
    · simp only [pairWeight, hx, ite_true]
      rw [sum_on (strip H n x) _ (fun y => 88*A^2 * (weight n (radius (y-x)))^2),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
    simp [pairWeight, hx]
  simp only [legWeight, he]
  rw [sum_on H _ (fun _ => 88*A^2 * (n : ℝ)^2), ← Finset.sum_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  ring

theorem result (hn : 0 < n) (hL : 2*n ≤ L.val) (h : Band n A H φ) (P : Walk L) :
    (∑ d, P.line (mask (a n) d φ) * P.line (mask (c n) d φ)) / mass L.val n ≤
      (∑ x, P.legs x * legWeight H n A x) +
      ∑ x, ∑ y, P.visit x * P.visit y * pairWeight H n A x y := by
  rw [weight_eq_sum _ _ _ P.legs (fun x y => P.visit x * P.visit y)]
  exact average hn hL h P

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
