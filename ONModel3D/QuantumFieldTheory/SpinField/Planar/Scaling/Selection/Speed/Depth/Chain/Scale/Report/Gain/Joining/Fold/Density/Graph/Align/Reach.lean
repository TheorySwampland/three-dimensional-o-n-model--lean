module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Charge the change of lattice origin only through the difference
of the two physical origins. Translating the whole graph leaves the
size of the admissible window unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Network Critical Real
open Network.Flow (Frame)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {B W : ℝ} {D j : ℕ} {i : ℤ}

theorem reach (F : Frame κ) (hW : 1 ≤ W)
    (hd : 2*((B + log 24)/log F.period + 1) ≤ D)
    (hj : (D:ℝ)*W ≤ j) :
    24*exp (B*W) ≤ F.period^(j/2) := by
  have h₁ : (j:ℝ) ≤ 2*((j/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : j ≤ 2*(j/2)+1)
  have h₂ : (B + log 24)/log F.period*W ≤ ((j/2:ℕ):ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hd (zero_le_one.trans hW),hj,hW,h₁]
  rw [div_mul_eq_mul_div,div_le_iff₀ (log_pos F.period_gt)] at h₂
  rw [← exp_log (by norm_num : (0:ℝ) < 24),← exp_add,
    ← exp_log F.period_pos,← exp_natCast_mul,exp_le_exp]
  linarith only [h₂,le_mul_of_one_le_right (log_pos (by norm_num : (1:ℝ) < 24)).le hW]

theorem travel (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hd : 2*((B + log 24)/log F.period + 1) ≤ D) (hj : (D:ℝ)*W ≤ j)
    {t : F.Tone} {z₀ z' : Point 2}
    (hz : radius (z' + F.period^i • Limb.origin t - z₀) ≤ exp (B*W)) :
    ‖displacement t (z₀-z') j i‖ ≤ F.period^(3*j/2) / 8 := by
  have hp : 1 ≤ F.period^j := one_le_pow₀ F.period_gt.le
  have he := one_le_exp_iff.mpr (mul_nonneg hB (zero_le_one.trans hW))
  have h : radius (z₀-z' - F.period^i • Limb.origin t) ≤ 9 * (exp (B*W)/9) := by
    rw [show z₀-z' - F.period^i • Limb.origin t = -(z'+F.period^i • Limb.origin t-z₀) by abel,
      Stress.Geometry.radius_neg]
    linarith only [hz]
  refine (mem_box_norm.mp (Signal.bound (Signal.step F j) h)).trans ?_
  refine (Nat.ceil_lt_add_one (by have := F.period_pos; unfold Signal.step; positivity)).le.trans ?_
  change ((F.period^j)⁻¹ + 9*(exp (B*W)/9))/(F.period^j)⁻¹ + 1 ≤ _
  rw [add_div,div_self (inv_pos.mpr (pow_pos F.period_pos _)).ne',div_inv_eq_mul,
    show 3*j/2 = j/2+j by omega,pow_add]
  linarith only [mul_le_mul_of_nonneg_right (reach F hW hd hj) (zero_le_one.trans hp),
    one_le_mul_of_one_le_of_one_le he hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
