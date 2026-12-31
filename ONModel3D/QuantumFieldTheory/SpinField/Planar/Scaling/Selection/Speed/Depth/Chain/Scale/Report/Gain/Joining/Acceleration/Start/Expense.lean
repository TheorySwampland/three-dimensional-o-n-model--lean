module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Operation
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Only the width lost in a single differentiation depends on the total degree. The explicit coefficient derivative and the insertion each use one part of that allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Operation

open Finset

variable {D : Operation G} {C : ℝ}

structure Expense (D : Operation G) (n : ℕ) (C : ℝ) : Prop where
  one : 1 ≤ C
  relax : ∀ k < n, ‖D.relax k‖ ≤ 1
  insert : ∀ k < n, ∀ i, ‖D.insert k i‖ ≤ n * C^(i+1)

private theorem charge (C : ℝ) (n : ℕ) (A : ℝ) {i m : ℕ} (hi : i ≤ m) :
    n * C^(i+1) * (A * (2*C)^(m-i)) =
      ((1:ℝ)/2)^i * (n * C * A * (2*C)^m) := by
  have he : (1/2:ℝ)^i * (2*C)^m = C^i * (2*C)^(m-i) := by
    conv_lhs => rhs; rw [← Nat.add_sub_of_le hi,pow_add]
    rw [← mul_assoc,← mul_pow]
    congr 2
    ring
  rw [pow_succ]
  calc
    _ = n * C * A * (C^i * (2*C)^(m-i)) := by ring
    _ = _ := by rw [← he]; ring

private theorem inserted {A : ℝ} (hd : D.Expense n C) (hk : k < n) (hA : 0 ≤ A)
    (P : ℕ → V [×l]→L[ℝ] G) (hP : ∀ i ≤ m, ‖P i‖ ≤ A*(2*C)^i) :
    ‖∑ i ∈ range (m+1), (D.insert k i).compContinuousMultilinearMap (P (m-i))‖ ≤
      2 * (n * C * A * (2*C)^m) := by
  have hc : 0 < C := one_pos.trans_le hd.one
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ i ∈ range (m+1), ((1:ℝ)/2)^i * (n*C*A*(2*C)^m))
    (sum_le_sum fun i hi => ?_) ?_
  · rw [← charge C n A (Nat.le_of_lt_succ (mem_range.mp hi))]
    exact ((D.insert k i).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul (hd.insert k hk i) (hP _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity))
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)

theorem step_bound {A : ℝ} (hd : D.Expense n C) (hk : k < n) (hm : m < n)
    (hA : 0 ≤ A) (P : ℕ → V [×l]→L[ℝ] G)
    (hP : ∀ i ≤ m+1, ‖P i‖ ≤ A*(2*C)^i) :
    ‖D.step k P m‖ ≤ (4*C*n)*A*(2*C)^m := by
  have hc : 0 < C := one_pos.trans_le hd.one
  rw [step]
  refine (norm_add_le _ _).trans ((add_le_add (b := n * (A*(2*C)^(m+1))) ?_
    (inserted hd hk hA P (fun i hi => hP i (hi.trans (Nat.le_succ _))))).trans ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul (Nat.cast_le.mpr (show m+1 ≤ n from hm)) ?_ (norm_nonneg _) (Nat.cast_nonneg n)
    exact ((D.relax k).norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hd.relax k hk)).trans (hP _ le_rfl))
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem jet_bound (hd : D.Expense n C) (P : V [×l]→L[ℝ] G) (h : k+m ≤ n) :
    ‖D.jet P k m‖ ≤ (4*C*n)^k * ‖P‖ * (2*C)^m := by
  have hc : 0 < C := one_pos.trans_le hd.one
  induction k generalizing m with
  | zero =>
    simp only [jet]
    split
    · subst m
      simp
    · rw [norm_zero]
      positivity
  | succ k ih =>
    rw [jet,pow_succ',mul_assoc (4*C*n) ((4*C*n)^k)]
    exact step_bound hd (by omega) (by omega) (by positivity) _ fun i hi => ih (m := i) (by omega)

end Operation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
