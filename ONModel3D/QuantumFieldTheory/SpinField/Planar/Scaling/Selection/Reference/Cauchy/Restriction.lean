module

public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Compress the complex derivative to the chosen real directions
and real readings. The compression itself is continuous linear, so
the same construction applies to the second derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (I : V →L[ℝ] E) (P : F →L[ℝ] W)

def linear : (E →L[ℂ] F) →ₗ[ℝ] (V →L[ℝ] W) where
  toFun L := P.comp ((L.restrictScalars ℝ).comp I)
  map_add' L M := by ext v; simp
  map_smul' c L := by ext v; simp

theorem linear_bound (L : E →L[ℂ] F) : ‖linear I P L‖ ≤ ‖P‖ * ‖I‖ * ‖L‖ := by
  have h1 := P.opNorm_comp_le ((L.restrictScalars ℝ).comp I)
  have h2 := (L.restrictScalars ℝ).opNorm_comp_le I
  rw [ContinuousLinearMap.norm_restrictScalars] at h2
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring))

def compress : (E →L[ℂ] F) →L[ℝ] (V →L[ℝ] W) :=
  (linear I P).mkContinuous _ (linear_bound I P)

theorem norm_compress (hi : ‖I‖ ≤ 1) (hp : ‖P‖ ≤ 1) : ‖compress I P‖ ≤ 1 := by
  refine (compress I P).opNorm_le_bound zero_le_one fun L => ?_
  exact (linear_bound I P L).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul hp hi (norm_nonneg _) zero_le_one).trans_eq (mul_one _)) (norm_nonneg _))

theorem restricted {f : E → F} {x : V} {L : E →L[ℂ] F} (h : HasFDerivAt f L (I x)) :
    HasFDerivAt (fun y => P (f (I y))) (compress I P L) x :=
  P.hasFDerivAt.comp x ((h.restrictScalars ℝ).comp x I.hasFDerivAt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy
