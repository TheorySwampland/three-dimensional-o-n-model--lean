module

public import ONModel3D.StatisticalMechanics.Susceptibility.Parameter.Definition

/-! The three scalar bounds behind response/slice (1). The weak-field mass
estimate pays for the missing factor h² in the squared-tail term. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bulk

open Annulus (width)

variable {s h C D J Q : ℝ} {n : ℕ}

theorem tail_bound (hp : Parameter.Bounds s n) (hC : 0 < C) (hD : 0 < D)
    (hm : 1 ≤ D * h^2 * s ^ (11/3 : ℝ))
    (hQ : Q ≤ C * (s^2 / (n : ℝ)^3)) :
    Q ≤ C*D * (h^2 * (s * (width s)^2)) := by
  calc
    Q ≤ C * (s^2 / (n : ℝ)^3) := hQ
    _ ≤ D * h^2 * s ^ (11/3 : ℝ) * (C * (s^2 / (n : ℝ)^3)) :=
      le_mul_of_one_le_left (by positivity) hm
    _ = C * D * h^2 * (s ^ (11/3 : ℝ) * (s^2 / (n : ℝ)^3)) := by ring
    _ ≤ C * D * h^2 * (s * (width s)^2) :=
      mul_le_mul_of_nonneg_left hp.slice_le (by positivity)
    _ = _ := by ring

theorem bound (hp : Parameter.Bounds s n) (hC : 0 < C) (hD : 0 < D)
    (hm : 1 ≤ D * h^2 * s ^ (11/3 : ℝ)) (hJ : J ≤ C * (s / Real.log s))
    (hQ : Q ≤ C * (s^2 / (n : ℝ)^3)) :
    (n : ℝ)^2 * (h^2*s) + (h*s)^2 * J + Q ≤
      (1 + C + C*D) * (h^2 * (s * (width s)^2)) := by
  have h₁ : (n : ℝ)^2 * (h^2*s) ≤ 1 * (h^2 * (s * (width s)^2)) :=
    (mul_le_mul_of_nonneg_right hp.time_le
      (mul_nonneg (sq_nonneg h) (zero_le_one.trans hp.one_le))).trans_eq (by ring)
  have h₂ : (h*s)^2 * J ≤ C * (h^2 * (s * (width s)^2)) := by
    apply (mul_le_mul_of_nonneg_left hJ (sq_nonneg _)).trans
    rw [← hp.width_eq]
    exact le_of_eq (by ring)
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add h₁ h₂) (tail_bound hp hC hD hm hQ)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bulk
