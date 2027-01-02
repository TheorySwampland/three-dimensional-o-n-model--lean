module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Witness
import Mathlib.Tactic.Linarith

/-! A diagram already in the common window supplies any of its
items as a reference when another measured limb is joined to it.
Both the center and the two bounds on the first radius are in
physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network Real
open Network.Flow (Frame)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} (F : Frame κ) {B W : ℝ}

def retained (B : ℝ) := max (bound F B) (2*Tree.scope F *B + log F.period)

theorem retained_le (B : ℝ) : B ≤ retained F B :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem log_scope : log F.period ≤ Tree.scope F :=
  le_add_of_nonneg_left (inv_pos.mpr (mul_pos (Flow.gapRate_pos _) Volume.unitVolume_pos)).le

variable {F} {v : Flow.Family} {t t₀ : F.Tone} {x : Point 2} {a : ℤ}

theorem anchor (hB : 0 ≤ B) (hW : 1 ≤ W) (hs : Measure.Scope t₀ t x a v (B*W)) (i : Fin v.1) :
    exp (-(retained F B * W)) ≤ F.period^a * (v.2 i).first ∧
    F.period^a * (v.2 i).first ≤ exp (retained F B * W) ∧
    radius (x + F.period^a • (v.2 i).center - Limb.origin t₀) ≤ exp (retained F B * W) := by
  let n := Flow.period F.ratio.val F.period v + a
  obtain ⟨j,hj,hc⟩ := rescaled hs.label a i
  rw [← hj,← hc]
  have hw := zero_le_one.trans hW
  have hb := mul_nonneg hB hw
  have hp := log_pos F.period_gt
  have hl : |(n:ℝ)| ≤ B*W := hs.clock
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hl).1 hp.le
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hl).2 hp.le
  have h₃ := mul_le_mul_of_nonneg_right (log_scope F) hb
  have h₄ := mul_le_mul_of_nonneg_left hs.size (Tree.scope_pos F).le
  have h₅ : (2*Tree.scope F * B + log F.period) * W ≤ retained F B * W :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hw
  have h₆ := le_mul_of_one_le_right hp.le hW
  have h₇ := mul_nonneg (Tree.scope_pos F).le hb
  have hf := (t.val.val.2 j).first_pos
  have h₈ := log_le_log (exp_pos _) (Tree.first_lower t j)
  rw [log_exp] at h₈
  have h₉ := log_le_log hf (((t.val.val.2 j).first_le F.ratio_ge).trans
    ((Flow.last_le_breadth _ _ j).trans t.val.property.2.2.le))
  refine ⟨?_,?_,?_⟩
  · rw [← le_log_iff_exp_le (mul_pos (zpow_pos F.period_pos _) hf),
      log_mul (zpow_pos F.period_pos _).ne' hf.ne',log_zpow]
    linarith only [h₁,h₃,h₄,h₅,h₆,h₈,hp]
  · rw [← log_le_iff_le_exp (mul_pos (zpow_pos F.period_pos _) hf),
      log_mul (zpow_pos F.period_pos _).ne' hf.ne',log_zpow]
    linarith only [h₂,h₃,h₅,h₆,h₇,h₉]
  have hn : F.period^n ≤ exp (rate F B*W) := by
    rw [← log_le_iff_le_exp (zpow_pos F.period_pos _),log_zpow,rate]
    linarith only [h₂,h₃,hb]
  have ho := origin t j
  rw [Flow.radius_flip] at ho
  exact (nearby hB hW ho hn hs.center).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end
