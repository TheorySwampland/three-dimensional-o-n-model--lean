module

public import UniqueCFT.Analysis.Rigidity.Center
import Mathlib.Tactic.Linarith

/-! The reciprocal slope exponent gives the extra power of the
residual. The two-point estimate uses the same potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter UniqueCFT.Rigidity
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {f : E → E}

theorem potential_of_center (p : Center f) :
    ∃ (U : E → ℝ) (a L D δ : ℝ), 0 < a ∧ 0 < L ∧ 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ᶠ x in 𝓝 (0:E), |U x| ≤ D * ‖f x‖ ^ (1+δ)) ∧
      (∀ᶠ z : E × E in 𝓝 (0,0),
        a * ‖f z.1‖ ^ 2 - L * ‖z.2-z.1-f z.1‖ ^ 2 ≤ U z.2 - U z.1) := by
  have hp : 0 < p.p := lt_of_lt_of_le (by norm_num) p.half
  have hi : 1 < p.p⁻¹ := (one_lt_inv₀ hp).mpr p.lt_one
  have hu : p.p⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith only [p.half])
  refine ⟨p.H, p.a, p.L, p.b ^ p.p⁻¹, p.p⁻¹ - 1, p.pos, p.cost_pos,
    Real.rpow_nonneg p.slope_pos.le _, sub_pos.mpr hi, by linarith only [hu], ?_, p.gain⟩
  filter_upwards [p.slope] with x hx
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hx (inv_nonneg.mpr hp.le)
  rw [Real.rpow_rpow_inv (abs_nonneg _) hp.ne',
    Real.mul_rpow p.slope_pos.le (norm_nonneg _)] at h
  rwa [add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
