module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Definition

/-! The linear bounds on the pressure make its convex conjugate finite.
A quadratic upper bound near zero makes the conjugate strictly positive
at every positive density. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual

open Pressure

variable {g : ℝ → ℝ} {A B b v : ℝ}

theorem product_le (μ v : ℝ) : μ * v ≤ |μ| * |v| :=
  (le_abs_self _).trans_eq (abs_mul _ _)

theorem affine_le (hl : Linear g b A) (hv : |v| ≤ b) (μ : ℝ) : μ * v - g μ ≤ A := by
  have h := (product_le μ v).trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
  linarith only [h, hl μ]

theorem lub (h : ∀ b : ℝ, ∃ C : ℝ, Pressure.Linear g b C) (v : ℝ) :
    IsLUB (Set.range fun μ => μ * v - g μ) (Pressure.dual g v) := by
  obtain ⟨C, hC⟩ := h |v|
  refine isLUB_csSup (Set.range_nonempty _) ⟨C, ?_⟩
  rintro _ ⟨μ, rfl⟩
  exact affine_le hC le_rfl μ

theorem dual_le {D : ℝ} (h : ∀ μ : ℝ, μ * v - g μ ≤ D) : dual g v ≤ D := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨μ, rfl⟩
  exact h μ

theorem unit (hl : Linear g 1 A) (hv : |v| ≤ 1) : dual g v ≤ A :=
  dual_le (affine_le hl hv)

theorem positive (hB : 0 < B) (hg : Shape B g)
    (h : ∀ b : ℝ, ∃ D : ℝ, Linear g b D) (hv : 0 < v) : 0 < dual g v := by
  let t := min 1 (v / (2 * B))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht₁ : |t| ≤ 1 := by rw [abs_of_pos ht]; exact min_le_left _ _
  have ht₂ : t * (2 * B) ≤ v := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine lt_of_lt_of_le ?_ ((lub h v).1 (Set.mem_range_self t))
  change 0 < t * v - g t
  have hmul := mul_le_mul_of_nonneg_left ht₂ ht.le
  linarith only [hmul, hg.small t ht₁, mul_pos ht hv]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual
