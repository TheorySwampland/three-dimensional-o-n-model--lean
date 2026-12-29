module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ball
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The positive reshuffled cone is closed and convex. Its intersection
with the Frobenius unit ball is compact and convex. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.Frobenius

theorem continuous_reshuffle {I : Type} : Continuous (reshuffle (I := I)) := by
  apply continuous_matrix
  rintro ⟨i,k⟩ ⟨j,l⟩
  change Continuous (fun A : Matrix (D I) (D I) ℝ => A (i,j) (k,l))
  exact continuous_apply_apply (i,j) (k,l)

variable {I : Type} [Fintype I]

private theorem norm_sq_eq_trace (Z : Matrix (D I) (D I) ℝ) :
    ‖Z‖^2 = (Zᵀ*Z).trace := by
  have hn : 0 ≤ ∑ i : D I, ∑ j : D I, ‖Z i j‖^(2:ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt hn]
  simp only [Real.rpow_two,Real.norm_eq_abs,abs_mul_abs_self,Matrix.trace,diag_apply,Matrix.mul_apply,
    transpose_apply,pow_two]
  rw [Finset.sum_comm]

private theorem ball_eq (I : Type) [Fintype I] :
    ball I = {Z | 0 ≤ reshuffle Z} ∩ Metric.closedBall (0 : Matrix (D I) (D I) ℝ) 1 := by
  ext Z
  have h : ‖Z‖^2 ≤ 1 ↔ ‖Z‖ ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg Z) zero_le_one)
  simp only [ball,Set.mem_inter_iff,Set.mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,
    ← norm_sq_eq_trace,h]

theorem ball_compact (I : Type) [Fintype I] : IsCompact (ball I) := by
  have hs : IsClosed {Z : Matrix (D I) (D I) ℝ | 0 ≤ reshuffle Z} :=
    isClosed_Ici.preimage continuous_reshuffle
  rw [ball_eq]
  exact (isCompact_closedBall 0 1).of_isClosed_subset (hs.inter Metric.isClosed_closedBall)
    Set.inter_subset_right

theorem ball_convex (I : Type) [Fintype I] : Convex ℝ (ball I) := by
  rw [ball_eq]
  refine Convex.inter ?_ (convex_closedBall 0 1)
  intro X hx Y hy a b ha hb _
  change 0 ≤ reshuffle (a • X + b • Y)
  rw [reshuffle_add,reshuffle_smul,reshuffle_smul]
  exact ((hx.posSemidef.smul ha).add (hy.posSemidef.smul hb)).nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
