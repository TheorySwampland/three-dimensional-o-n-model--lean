module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadratic

/-! Common fixed-order tests for the two magnetic columns in
`heated/transfer.md` (3). The two columns are the expectation with no
outer word and the expectation with that word divided by its mean.
Subtract them only after applying the same signed derivative stencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Set Finset

/-- The two derivative tests use the same scales and coefficients.
`P` controls the two undifferentiated columns, `R` their fixed-order
Taylor errors. The entries `X j` and `Y j` are the two heat windows
at the same scale. -/
structure Jet (m : ℕ) (c X Y : Fin m → ℝ) (U A u a P R D L E : ℝ) : Prop where
  size : |U| + |A| ≤ P
  cost : ∑ j, |c j| ≤ D
  first : |u - ∑ j, c j * X j| ≤ R
  second : |a - ∑ j, c j * Y j| ≤ R
  test : ∀ j, |Y j * U - A * X j| ≤ |L| + E / 2
  remainder : P * R ≤ D * (E / 2)

namespace Jet

variable {m : ℕ} {c X Y : Fin m → ℝ} {U A u a P R D L E : ℝ}

/-- The two large direct products cancel before any absolute values are
taken. Only the Taylor errors are charged the crude magnetic estimate. -/
theorem determinant (h : Jet m c X Y U A u a P R D L E) (hE : 0 ≤ E) :
    |(a-u) * U - (A-U) * u| ≤ D * (|L| + E) := by
  let x := ∑ j, c j * X j
  let y := ∑ j, c j * Y j
  have hR := (abs_nonneg _).trans h.first
  have h₀ : |y * U - A * x| ≤ D * (|L| + E / 2) := by
    have he : y * U - A * x = ∑ j, c j * (Y j * U - A * X j) := by
      unfold x y
      rw [sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, |c j| * (|L| + E / 2) := sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h.test j) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right h.cost (by positivity)
  have h₁ : |(a-y) * U - A * (u-x)| ≤ D * (E / 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, mul_comm |a-y|]
    refine (add_le_add (mul_le_mul_of_nonneg_left h.second (abs_nonneg U))
      (mul_le_mul_of_nonneg_left h.first (abs_nonneg A))).trans ?_
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right h.size hR).trans h.remainder
  rw [show (a-u) * U - (A-U) * u =
    (y * U - A * x) + ((a-y) * U - A * (u-x)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))

end Jet

/-- Move a single local table with both columns evaluated along the
same path. The number of derivative samples is fixed along that path. -/
theorem Motion.of_jet {m : ℕ} {U A : ℝ → ℝ} {D L E : ℝ}
    (hE : 0 ≤ E) (hl : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ D * U x ^ 2)
    (hj : ∀ x ∈ Icc (0 : ℝ) 1, ∃ u a c X Y P R,
      HasDerivWithinAt U u (Icc 0 1) x ∧ HasDerivWithinAt A a (Icc 0 1) x ∧
      Jet m c X Y (U x) (A x) u a P R D L E) :
    Motion U (A-U) D (|L| + E) := by
  refine ⟨hl, fun x hx => ?_⟩
  obtain ⟨u, a, c, X, Y, P, R, hu, ha, h⟩ := hj x hx
  exact ⟨u, a-u, hu, ha.sub hu, h.determinant hE⟩

/-- Fixed-order freedom in the derivative replacement. Choose the
Taylor order before choosing the smaller separation exponent `a`, since
the cost `K n` may depend on that order. -/
theorem derivative_order {δ M : ℝ} (hδ : 0 < δ) (K : ℕ → ℝ) :
    ∃ n : ℕ, ∃ a > (0 : ℝ), a < δ/8 ∧
      ∀ S ≥ (1 : ℝ), S ^ (2*M + a*K n) * (S ^ (-δ/2)) ^ n ≤ S ^ (-(10 : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2*M+11)/(δ/2))
  have hn' := (div_lt_iff₀' (half_pos hδ)).mp hn
  obtain ⟨a, ha, ha'⟩ := exists_between (show 0 < min (δ/8) (1 / (|K n| + 1)) by positivity)
  obtain ⟨haδ, hak⟩ := lt_min_iff.mp ha'
  have hk := (lt_div_iff₀ (by positivity : 0 < |K n| + 1)).mp hak
  refine ⟨n, a, ha, haδ, fun S hS => ?_⟩
  have hp := zero_lt_one.trans_le hS
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hS
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (K n)) ha.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
