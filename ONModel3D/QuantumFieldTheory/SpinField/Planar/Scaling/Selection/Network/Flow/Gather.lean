module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Period
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Sum the coefficients of a table against a bounded sequence of columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter
open scoped Topology

variable {W K V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ → V →L[ℝ] K →L[ℝ] K} {c : ℕ → ℝ}

omit [CompleteSpace K] in
theorem gather_bound (hm : ∀ n, ‖m n‖ ≤ c n) (v : V) (t : Seq (Column W K)) (n : ℕ) :
    ‖(m n v).comp (t n)‖ ≤ c n * (‖v‖ * ‖t‖) := by
  have hc := (norm_nonneg (m n)).trans (hm n)
  calc
    _ ≤ ‖m n v‖ * ‖t n‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (c n * ‖v‖) * ‖t‖ := mul_le_mul (((m n).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hm n) (norm_nonneg v))) (t.norm_apply n) (norm_nonneg _)
        (mul_nonneg hc (norm_nonneg v))
    _ = _ := mul_assoc _ _ _

theorem gather_summable (hm : ∀ n, ‖m n‖ ≤ c n) (hc : Summable c) (v : V)
    (t : Seq (Column W K)) : Summable fun n => (m n v).comp (t n) :=
  .of_norm_bounded (hc.mul_right _) (gather_bound hm v t)

/-- The functional which applies the coefficients of a table to a sequence
of columns and adds the results. -/
def gather (hm : ∀ n, ‖m n‖ ≤ c n) (hc : Summable c) : V →L[ℝ] Update W K :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun v (t : Seq (Column W K)) => ∑' n, (m n v).comp (t n))
      (fun v w t => by
        rw [← (gather_summable hm hc v t).tsum_add (gather_summable hm hc w t)]
        exact tsum_congr fun n => by rw [map_add,ContinuousLinearMap.add_comp])
      (fun a v t => by
        rw [← tsum_const_smul'' a]
        exact tsum_congr fun n => by rw [map_smul,ContinuousLinearMap.smul_comp])
      (fun v s t => by
        rw [← (gather_summable hm hc v s).tsum_add (gather_summable hm hc v t)]
        exact tsum_congr fun n => ContinuousLinearMap.comp_add _ _ _)
      (fun a v t => by
        rw [← tsum_const_smul'' a]
        exact tsum_congr fun n => ContinuousLinearMap.comp_smul _ _ _)) (∑' n, c n) fun v t => by
    refine (tsum_of_norm_bounded (hc.mul_right (‖v‖ * ‖t‖)).hasSum (gather_bound hm v t)).trans ?_
    rw [tsum_mul_right,mul_assoc]

theorem gather_apply (hm : ∀ n, ‖m n‖ ≤ c n) (hc : Summable c) (v : V) (t : Seq (Column W K)) :
    HasSum (fun n => (m n v).comp (t n)) (gather hm hc v t) :=
  (gather_summable hm hc v t).hasSum

/-- Multiply all columns of a sequence from the left. -/
def scaleLeft : (K →L[ℝ] K) →L[ℝ] Seq (Column W K) →L[ℝ] Seq (Column W K) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun D (t : Seq (Column W K)) =>
        Seq.of (fun n => D.comp (t n)) (‖D‖ * ‖t‖) fun n =>
          (D.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (t.norm_apply n) (norm_nonneg _)))
      (fun D D' t => by ext1 n; exact ContinuousLinearMap.add_comp _ _ _)
      (fun a D t => by ext1 n; exact ContinuousLinearMap.smul_comp _ _ _)
      (fun D s t => by ext1 n; exact ContinuousLinearMap.comp_add _ _ _)
      (fun a D t => by ext1 n; exact ContinuousLinearMap.comp_smul _ _ _)) 1 fun D t => by
    rw [one_mul]
    exact Seq.norm_of (by positivity) fun n =>
      (D.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (t.norm_apply n) (norm_nonneg _))

omit [CompleteSpace K] in
theorem scaleLeft_apply (D : K →L[ℝ] K) (t : Seq (Column W K)) (n : ℕ) :
    scaleLeft D t n = D.comp (t n) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
