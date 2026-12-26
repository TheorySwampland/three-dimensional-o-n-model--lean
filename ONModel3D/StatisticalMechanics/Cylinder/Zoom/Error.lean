module

public import ONModel3D.StatisticalMechanics.Cylinder.Zoom.Coefficient
import Mathlib.Tactic

/-! Assemble the four angular errors after the two normalizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Zoom

open MeasureTheory Set Filter Rotor Chart Direction
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+} {β ρ C b ε : ℝ} {r : ℕ}

theorem combine {x y u v : ℂ} {m q η X : ℝ}
    (hm : 0 < m) (he : 0 < ε) (hη : (m + 1) * η = ε / 8)
    (hq : ‖q‖ ≤ m + 1) (hd : ‖q - m‖ * X < ε / 8)
    (hx : ‖x - y‖ < η) (hy : ‖y‖ ≤ X) (hu : ‖y - u‖ < η)
    (hv : ‖m • u - v‖ < ε / 8) : ‖q • x - v‖ < ε := by
  have h₁ : ‖q • (x - y)‖ ≤ ε / 8 := by
    rw [norm_smul, ← hη]
    exact mul_le_mul hq hx.le (norm_nonneg _) (by positivity)
  have h₂ : ‖(q - m) • y‖ ≤ ε / 8 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans hd.le
  have h₃ : ‖m • (y - u)‖ ≤ ε / 8 := by
    rw [norm_smul, Real.norm_of_nonneg hm.le, ← hη]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hu.le (norm_nonneg _) (by positivity)
  have h₄ := norm_add_le_of_le (norm_add_le_of_le h₁ h₂) (norm_add_le_of_le h₃ hv.le)
  have h : q • x - v =
      (q • (x - y) + (q - m) • y) + (m • (y - u) + (m • u - v)) := by
    rw [smul_sub, sub_smul, smul_sub]
    abel
  rw [h]
  exact h₄.trans_lt (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Zoom
end
