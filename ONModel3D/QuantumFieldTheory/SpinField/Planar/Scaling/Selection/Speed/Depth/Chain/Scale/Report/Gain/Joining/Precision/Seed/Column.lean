module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Replace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Lift a scalar menu to labelled linear columns. The same word
graph supplies both the unchanged letter and the part depending
on the selected probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]


open UniqueCFT.Report (Law)
open Lift (replace push replace_sum replace_cost replace_test)

variable {W A : Type} [Fintype W] [Fintype A]
    (K : W → Law A) (p : Law A) (q : W → G) (f : W → V →L[ℝ] ℝ) (J : V →L[ℝ] G)

def column (a : A) : V →L[ℝ] G :=
  replace K p (fun w => (f w).smulRight (q w)) J a

theorem column_sum (v : V) : ∑ a, column K p q f J a v = J v := by
  unfold column
  rw [← _root_.sum_apply,replace_sum]

theorem column_bound {C : ℝ} (hf : ∀ w, ‖f w‖ ≤ C) (a : A) :
    ‖column K p q f J a‖ ≤ 2 * (C * Activity.size q) + ‖J‖ := by
  refine (single_le_sum (s := univ) (f := fun i => ‖column K p q f J i‖)
    (fun i _ => norm_nonneg _) (mem_univ a)).trans ?_
  refine (replace_cost _ _ _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl)
  rw [Activity.size,Activity.size,mul_sum]
  exact sum_le_sum fun w _ => (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
    (mul_le_mul_of_nonneg_right (hf w) (norm_nonneg _))

theorem column_test (O : G →L[ℝ] ℝ) (v : V)
    (h : ∑ w, O (q w) * f w v = O (J v)) (a : A) :
    O (column K p q f J a v) = ∑ w, (K w).mass a * (O (q w) * f w v) := by
  let φ : (V →L[ℝ] G) →ₗ[ℝ] ℝ :=
    { toFun := fun u => O (u v)
      map_add' := by intros; rw [_root_.add_apply,map_add]
      map_smul' := by intros; rw [_root_.smul_apply,map_smul]; rfl }
  have ht : φ J = φ (∑ w, (f w).smulRight (q w)) := by
    change O (J v) = O ((∑ w, (f w).smulRight (q w)) v)
    rw [_root_.sum_apply,map_sum,← h]
    exact sum_congr rfl fun w _ => by rw [ContinuousLinearMap.smulRight_apply,
      map_smul,smul_eq_mul,mul_comm]
  refine (replace_test K p _ J φ ht a).trans ?_
  rw [push,map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul,smul_eq_mul]
  change _ * O ((f w).smulRight (q w) v) = _
  rw [ContinuousLinearMap.smulRight_apply,map_smul,smul_eq_mul,mul_comm (f w v)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
