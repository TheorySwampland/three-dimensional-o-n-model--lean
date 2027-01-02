module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Control
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Ring

/-! Restore both direction norms, including zero directions and degree zero, from the scalar unit test of a multilinear coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Finset NormedSpace
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K w : ℝ} {n M : ℕ}

theorem unit (x : X) : ‖normalize x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  exact (norm_normalize h).le

theorem diagonal (L : Y →L[ℝ] ℝ) (U : X [×n]→L[ℝ] (X →L[ℝ] Y))
    (h : ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |L (U (fun _ => x) y)| ≤ K*‖w^M‖)
    (x y : X) :
    |L (U (fun _ => x) y)| ≤ K*‖w^M*‖x‖^n‖*‖y‖ := by
  have hx : U (fun _ => x) = ‖x‖^n • U (fun _ => normalize x) := by
    simpa only [norm_smul_normalize, prod_const,card_univ,Fintype.card_fin] using
      U.map_smul_univ (fun _ => ‖x‖) (fun _ => normalize x)
  let V := U (fun _ => normalize x)
  have hy : V y = ‖y‖ • V (normalize y) :=
    (congrArg V (norm_smul_normalize y).symm).trans (map_smul V _ _)
  rw [hx,_root_.smul_apply,hy,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (norm_nonneg _),norm_mul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h _ _ (unit x) (unit y)) (norm_nonneg _)) (pow_nonneg (norm_nonneg x) _)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
