module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Offset.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Narrow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The common additional step fits in the same four-thirds
window. At the chosen depth the first third already dominates
the unit error of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align.Offset

open Network Critical Real
open Network.Flow (Frame)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {B W : ℝ} {D j : ℕ} {i : ℤ}

theorem narrow (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hd : 3*((B + log 24)/log F.period + 1) ≤ D) (hj : (D:ℝ)*W ≤ j)
    {t : F.Tone} {z₀ z' : Point 2}
    (hz : radius (z' + F.period^i • Limb.origin t - z₀) ≤ exp (B*W)) :
    ‖displacement t (z₀-z') j i‖ ≤ F.period^(4*j/3) / 8 := by
  have h₁ : (j:ℝ) ≤ 3*((j/3:ℕ):ℝ)+2 := by exact_mod_cast (by omega : j ≤ 3*(j/3)+2)
  have h₂ : (B + log 24)/log F.period*W ≤ ((j/3:ℕ):ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hd (zero_le_one.trans hW),hj,hW,h₁]
  rw [div_mul_eq_mul_div,div_le_iff₀ (log_pos F.period_gt)] at h₂
  have ht : 24*exp (B*W) ≤ F.period^(j/3) := by
    rw [← exp_log (by norm_num : (0:ℝ) < 24),← exp_add,
      ← exp_log F.period_pos,← exp_natCast_mul,exp_le_exp]
    linarith only [h₂,le_mul_of_one_le_right (log_pos (by norm_num : (1:ℝ) < 24)).le hW]
  have he := one_le_exp_iff.mpr (mul_nonneg hB (zero_le_one.trans hW))
  have hp := ht.trans (pow_le_pow_right₀ F.period_gt.le (show j/3 ≤ j by omega))
  have hu := le_mul_of_one_le_left (pow_pos F.period_pos j).le he
  have h : radius (z₀-z' - F.period^i • Limb.origin t) ≤ 9 * (exp (B*W)/9) := by
    rw [show z₀-z' - F.period^i • Limb.origin t = -(z'+F.period^i • Limb.origin t-z₀) by abel,
      Stress.Geometry.radius_neg]
    linarith only [hz]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  refine (add_le_add (mem_box_norm.mp (Signal.bound (Signal.step F j) h)) le_rfl).trans ?_
  refine (add_le_add (Nat.ceil_lt_add_one
    (by have := F.period_pos; unfold Signal.step; positivity)).le le_rfl).trans ?_
  change ((F.period^j)⁻¹ + 9*(exp (B*W)/9))/(F.period^j)⁻¹ + 1 + 1 ≤ _
  rw [add_div,div_self (inv_pos.mpr (pow_pos F.period_pos _)).ne',div_inv_eq_mul,
    show 4*j/3 = j/3+j by omega,pow_add]
  linarith only [mul_le_mul_of_nonneg_right ht (pow_pos F.period_pos j).le,hu,hp,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align.Offset
end
