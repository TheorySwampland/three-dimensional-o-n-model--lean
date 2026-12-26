module

public import ONModel3D.StatisticalMechanics.Susceptibility.Response.Shift

/-! The periodic distance profile has slope at most one. The response
averaged over its starting point is bounded by the radial second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Compare

open Finset
open PhaseDiagram.Threshold (Cube Side)
open Response (volume)
open Profile (plain)
open Window (level radius)

variable {L : Side}

theorem distance_sq (x d : Cube L) :
    (plain (x 0) - plain ((x + d) 0)) ^ 2 ≤ (radius d : ℝ) ^ 2 := by
  have h := Window.abs_level_sub_le (x 0) ((x + d) 0)
  rw [Pi.add_apply, show x 0 - (x 0 + d 0) = -d 0 by abel, Window.level_neg] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (Nat.cast_le.mpr (Window.level_le_radius d 0))) 2

theorem plain_upper {T : Cube L → Cube L → ℝ} {K : Cube L → ℝ}
    (ht : ∀ x y, T x y = K (y - x)) (hk : 0 ≤ K) :
    Response.form 1 plain T ≤ volume L * ∑ d, (radius d : ℝ) ^ 2 * K d := by
  rw [Response.form_shift ht, mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hk d)
  simp only [Profile.increment, Pi.one_apply, one_mul]
  calc
    _ ≤ ∑ _x : Cube L, (radius d : ℝ) ^ 2 := sum_le_sum fun x _ => distance_sq x d
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Compare
end
