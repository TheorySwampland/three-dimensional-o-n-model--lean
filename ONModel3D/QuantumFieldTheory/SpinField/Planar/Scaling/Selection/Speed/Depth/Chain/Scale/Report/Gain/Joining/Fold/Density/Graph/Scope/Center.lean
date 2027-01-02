module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scale of a single surviving item pays for the displacement
of the chosen origin after restoring the true physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network Real
open Network.Flow (Frame)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {B W : ℝ} {i : ℤ} {x z : Point 2}

theorem nearby (hB : 0 ≤ B) (hW : 1 ≤ W) {c y : Point 2} (hd : radius (c-y) ≤ 5*F.period)
    (hp : F.period^i ≤ exp (rate F B*W))
    (hx : radius (x + F.period^i • y - z) ≤ exp (B*W)) :
    radius (x + F.period^i • c - z) ≤ exp (bound F B*W) := by
  have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (rate_ge F hB) (zero_le_one.trans hW))
  have h₂ : 0 < 5 * F.period := mul_pos (by norm_num) F.period_pos
  have h₃ : 0 < 1 + 5 * F.period := add_pos zero_lt_one h₂
  have he : rate F B + log (1+5*F.period) ≤ bound F B :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine (Flow.Room.triangle _ (x+F.period^i • y) _).trans ?_
  rw [add_sub_add_left_eq_sub,← smul_sub,Stress.Geometry.radius_smul (zpow_pos F.period_pos i).le]
  refine le_trans (b := exp (rate F B*W)*(1+5*F.period)) ?_ ?_
  · rw [mul_add,mul_one,add_comm]
    exact add_le_add (hx.trans h₁) (mul_le_mul hp hd (Flow.Room.radial_pos _ _) (exp_pos _).le)
  rw [← log_le_log_iff (mul_pos (exp_pos _) h₃) (exp_pos _),
    log_mul (exp_pos _).ne' h₃.ne',log_exp,log_exp]
  have h₄ := log_nonneg (le_add_of_nonneg_right h₂.le)
  linarith only [mul_le_mul_of_nonneg_right he (zero_le_one.trans hW),
    le_mul_of_one_le_right h₄ hW]

theorem rescaled {v : Flow.Family} {t : F.Tone}
    (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (a : ℤ) (p : Fin v.1) :
    let n := Flow.period F.ratio.val F.period v + a
    ∃ j : Fin t.val.val.1, F.period^n * (t.val.val.2 j).first = F.period^a * (v.2 p).first ∧
      F.period^n • (t.val.val.2 j).center = F.period^a • (v.2 p).center := by
  let i := Flow.period F.ratio.val F.period v
  let r := Flow.step F.period F.period_pos (-i)
  have he : F.period^(i+a) * r.val = F.period^a := by
    change F.period^(i+a) * F.period^(-i) = _
    rw [← zpow_add₀ F.period_pos.ne',show i+a + -i = a by omega]
  have h : ∃ j : Fin t.val.val.1, t.val.val.2 j = (v.2 p).scale r := by
    rw [ht]
    exact ⟨p,rfl⟩
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_,?_⟩
  · rw [hj,Flow.Item.first_scale,← mul_assoc,he]
  rw [hj,Flow.Item.center_scale,smul_smul,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end
