module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Shell
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Operator.Prod

/-! Keep the scalar powers separate until the signed derivatives of a fixed order have been formed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

def joint (P : V [×l]→L[ℝ] G) : (m : ℕ) → (ℝ × V) [×(l+m)]→L[ℝ] G
  | 0 => P.compContinuousLinearMap (fun _ => ContinuousLinearMap.snd ℝ ℝ V)
  | m+1 => ContinuousLinearMap.uncurryLeft (Ei := fun _ : Fin (l+m+1) => ℝ × V)
      ((ContinuousLinearMap.fst ℝ ℝ V).smulRight (joint P m))

theorem joint_eval (P : V [×l]→L[ℝ] G) (m : ℕ) (t : ℝ) (x : V) :
    joint P m (fun _ => (t,x)) = t^m • P (fun _ => x) := by
  induction m with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ m ih =>
    change t • joint P m (fun _ => (t,x)) = _
    rw [ih,smul_smul,pow_succ']

theorem joint_bound (P : V [×l]→L[ℝ] G) (m : ℕ) :
    ‖joint P m‖ ≤ ‖P‖ := by
  induction m with
  | zero =>
    rw [joint]
    exact (P.norm_compContinuousLinearMap_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
        (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_snd_le ..)))
  | succ m ih =>
    rw [joint,ContinuousLinearMap.uncurryLeft_norm,ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans ih

theorem joint_zero (m : ℕ) : joint (0 : V [×l]→L[ℝ] G) m = 0 := by
  apply norm_le_zero_iff.mp
  exact (joint_bound _ _).trans_eq norm_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
