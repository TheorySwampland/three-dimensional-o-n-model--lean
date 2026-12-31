module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Late layers use the reserve in their geometric decay to pay the entire exponential cutoff charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

variable {I X : Type} {S : Finset I} {m n j L : ℕ} {u c : ℝ}

theorem late_le (hc : c ≤ log 2 / 4) (h : m/4 < j) :
    exp (c*m) ≤ (2:ℝ)^j := by
  have hm : (m:ℝ) ≤ 4*j := by exact_mod_cast (by omega : m ≤ 4*j)
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_natCast_mul,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hm (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

theorem stamp_le (hc : c ≤ log 2 / 4) {w : I → ℂ} {i : I} (hi : i ∈ S) :
    stamp (keep S m j) (exp (c*m)) w i ≤ (2:ℝ)^j * ‖w i‖ := by
  rw [stamp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases h : j ≤ m/4
  · rw [keep,ite_eq_left h,ite_eq_left hi]
    exact one_le_pow₀ one_le_two
  rw [keep,ite_eq_right h,ite_eq_right (notMem_empty _)]
  exact late_le hc (by omega)

theorem charge {U : I → Finset X} {w : I → ℂ} {d : I → ℕ}
    (hc : c ≤ log 2 / 4)
    (hb : ∀ a, ∑ i ∈ S with a ∈ U i, ‖w i‖ * exp (2*(d i:ℝ)) ≤ u*(1/4)^j)
    (a : X) :
    ∑ i ∈ S with a ∈ U i,
      stamp (keep S m j) (exp (c*m)) w i * exp (2*(d i:ℝ)) ≤ u*(1/2)^j := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hb a)
    (by positivity : 0 ≤ (2:ℝ)^j)).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (stamp_le hc (mem_filter.mp hi).1) (Real.exp_pos _).le
  rw [mul_left_comm,← mul_pow]
  norm_num

def sumRate (L : ℕ) (u : ℝ) (j n : ℕ) :=
  ∑ i ∈ Ico j n, (L:ℝ)*(u*(1/2)^i)

theorem sumRate_le (hu : 0 ≤ u) (L n : ℕ) : sumRate L u 0 n ≤ 2*L*u := by
  rw [sumRate,← range_eq_Ico,← mul_sum,← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hu) (Nat.cast_nonneg _)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
