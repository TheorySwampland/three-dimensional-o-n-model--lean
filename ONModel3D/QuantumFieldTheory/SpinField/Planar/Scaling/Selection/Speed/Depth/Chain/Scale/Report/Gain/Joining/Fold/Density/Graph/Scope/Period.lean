module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Origin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single physical scale controls the period of the whole
drawing once its normalized expense is known. Use both sides of
the scale estimate so that negative periods are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network Real
open Network.Flow (Frame)
open scoped Classical

variable {κ : Type} (F : Frame κ) {B W : ℝ} {i : ℤ}

def rate (B : ℝ) := (1 + Tree.scope F)*B

def bound (B : ℝ) :=
  max B (max (1 + rate F B / log F.period) (rate F B + log (1+5*F.period)))

theorem rate_ge (hB : 0 ≤ B) : B ≤ rate F B :=
  le_mul_of_one_le_left hB (le_add_of_nonneg_right (Tree.scope_pos F).le)

theorem period (hB : 0 ≤ B) (hW : 1 ≤ W) {r : ℝ}
    (hr : exp (-(Tree.scope F * (B*W))) ≤ r) (hu : r ≤ F.period)
    (h₀ : exp (-(B*W)) ≤ F.period^i * r) (h₁ : F.period^i * r ≤ exp (B*W)) :
    |(i:ℝ)| ≤ bound F B * W ∧ F.period^i ≤ exp (rate F B*W) := by
  have ha := (exp_pos _).trans_le hr
  have h₂ := log_le_log (exp_pos _) hr
  have h₃ := log_le_log ha hu
  have h₄ := log_le_log (exp_pos _) h₀
  have h₅ := log_le_log ((exp_pos _).trans_le h₀) h₁
  rw [log_exp] at h₂
  rw [log_exp,log_mul (zpow_pos F.period_pos i).ne' ha.ne',log_zpow] at h₄
  rw [log_exp,log_mul (zpow_pos F.period_pos i).ne' ha.ne',log_zpow] at h₅
  have hw := zero_le_one.trans hW
  have hp := log_pos F.period_gt
  have hn : (i:ℝ)*log F.period ≤ rate F B*W := by unfold rate; linarith only [h₂,h₅]
  have hmax : 1 + rate F B / log F.period ≤ bound F B :=
    (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right hmax hw),?_⟩
  · rw [add_mul,one_mul,div_mul_eq_mul_div,abs_le]
    have h₆ := mul_le_mul_of_nonneg_right (rate_ge F hB) hw
    constructor
    · apply (mul_le_mul_iff_left₀ hp).mp
      rw [neg_mul,add_mul,div_mul_cancel₀ _ hp.ne']
      linarith only [h₃,h₄,h₆,le_mul_of_one_le_left hp.le hW]
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    exact hn.trans (le_add_of_nonneg_left (mul_nonneg hw hp.le))
  rw [← log_le_log_iff (zpow_pos F.period_pos _) (exp_pos _),log_zpow,log_exp]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end
