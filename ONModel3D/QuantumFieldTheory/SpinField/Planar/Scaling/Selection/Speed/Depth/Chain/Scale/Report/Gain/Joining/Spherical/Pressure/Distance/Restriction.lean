module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Regular
import Mathlib.Tactic.Positivity

/-! Restricting the derivative to an invariant sector costs only the dilation factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Tuning

variable {V W E F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : V → V →L[ℝ] W} {A L : E →L[ℝ] F} {u K H : ℝ} {x : V}

structure Restriction (D : V → V →L[ℝ] W) (x : V) (A L : E →L[ℝ] F) (u : ℝ) where
  i : E →L[ℝ] V
  j : F →L[ℝ] W
  origin : ∀ y, j (A y) = u • D 0 (i y)
  point : ∀ y, j (L y) = u • D x (i y)

namespace Restriction

variable (a : Restriction D x A L u)

theorem difference (y : E) :
    a.j ((L-A) y) = u • (D x-D 0) (a.i y) := by
  rw [_root_.sub_apply,map_sub,a.origin,a.point,
    _root_.sub_apply,smul_sub]

theorem measured (S : E ≃L[ℝ] E) (T : F ≃L[ℝ] F) (P : V ≃L[ℝ] V) (Q : W ≃L[ℝ] W)
    (hi : ∀ y, ‖P (a.i y)‖ ≤ ‖S y‖) (hj : ∀ w, ‖T w‖ ≤ ‖Q (a.j w)‖)
    (hd : ∀ v, ‖Q ((D x-D 0) v)‖ ≤ H * ‖x‖ * ‖P v‖)
    (hh : 0 ≤ H) (hk : ‖u‖ * H ≤ K) (y : E) :
    ‖T ((L-A) y)‖ ≤ K * ‖x‖ * ‖S y‖ := by
  refine (hj _).trans ?_
  rw [a.difference,map_smul,norm_smul]
  refine (mul_le_mul_of_nonneg_left ((hd _).trans
    (mul_le_mul_of_nonneg_left (hi _) (by positivity))) (norm_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) (norm_nonneg _)

end Restriction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
