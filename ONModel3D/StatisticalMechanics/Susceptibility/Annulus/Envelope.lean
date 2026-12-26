module

public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Definition

/-! A radial weight for the exterior part of response/annulus.md (3).
It majorizes u/r up to distance Q and u/r times (Q/r)³ thereafter.
After multiplication by the shell area it admits a telescoping bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus

open Finset

def envelope (u Q r : ℝ) : ℝ :=
  54 * u * Q ^ 3 / ((1 + r) * (Q + r + 1) ^ 3)

variable {u Q r : ℝ}

theorem envelope_nonneg (hu : 0 ≤ u) (hQ : 0 < Q) (hr : 0 ≤ r) : 0 ≤ envelope u Q r := by
  unfold envelope
  positivity

theorem inverse_le_envelope (hu : 0 ≤ u) (hQ : 0 < Q) (hr : 1 ≤ r) :
    u / r ≤ envelope u Q r * (max 1 (r / Q)) ^ 3 := by
  let m := max 1 (r / Q)
  have hr' := zero_lt_one.trans_le hr
  have ha : Q ≤ Q * m := le_mul_of_one_le_right hQ.le (le_max_left _ _)
  have hb : r ≤ Q * m := (div_le_iff₀' hQ).mp (le_max_right _ _)
  have hc : Q + r + 1 ≤ 3 * Q * m := by linarith
  have hd := mul_le_mul (show 1 + r ≤ 2 * r by linarith)
    (pow_le_pow_left₀ (by positivity) hc 3) (by positivity) (by positivity)
  rw [envelope, div_mul_eq_mul_div, div_le_div_iff₀ hr' (by positivity)]
  exact (mul_le_mul_of_nonneg_left hd hu).trans_eq (by unfold m; ring)

theorem envelope_step (hu : 0 ≤ u) (hQ : 0 < Q) (hr : 0 ≤ r) :
    (1 + r) ^ 2 * envelope u Q r ≤
      54 * u * Q ^ 3 * (1 / (Q + r) - 1 / (Q + r + 1)) := by
  have he : 1 / (Q + r) - 1 / (Q + r + 1) = 1 / ((Q + r) * (Q + r + 1)) := by
    field_simp
    ring
  rw [he]
  calc
    _ = 54 * u * Q ^ 3 * ((1 + r) / (Q + r + 1) ^ 3) := by
      unfold envelope
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) (by positivity)

theorem envelope_sum (hu : 0 ≤ u) (hQ : 0 < Q) (M : ℕ) :
    ∑ r ∈ range M, (1 + (r : ℝ)) ^ 2 * envelope u Q r ≤ 54 * u * Q ^ 2 := by
  let F (r : ℕ) := 1 / (Q + (r : ℝ))
  calc
    _ ≤ ∑ r ∈ range M, 54 * u * Q ^ 3 * (F r - F (r + 1)) := by
      refine sum_le_sum fun r _ => ?_
      simpa only [F, Nat.cast_add, Nat.cast_one, add_assoc] using
        envelope_step hu hQ (Nat.cast_nonneg r)
    _ ≤ 54 * u * Q ^ 3 * F 0 := by
      rw [← mul_sum, sum_range_sub']
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold F; positivity)) (by positivity)
    _ = _ := by simp only [F, Nat.cast_zero, add_zero]; field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus
end
