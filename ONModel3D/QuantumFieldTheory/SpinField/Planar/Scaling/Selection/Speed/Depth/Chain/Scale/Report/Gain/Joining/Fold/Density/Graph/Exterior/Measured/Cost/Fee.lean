module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Fee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Apply the paid ladder and vacuum costs before summing the finite endpoint lists. The same geometric factor controls the full jet at every positive shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Joint.Density (bridgeMatrix)
open Meet.Graph (Entries)
open Real (exp log)
open scoped Classical Matrix Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n T : ℕ} {A B Z R δ ε : ℝ}


variable {N : Tuning κ} {f : Flow.Family → Direction}

omit [Fintype κ] in
theorem load (F : Frame κ) (u : Wide) (w : Flow.Family) :
    Flow.load F.ratio.val F.cost u.val w ≤ F.fee w := by
  rw [Frame.fee,Flow.load,Flow.load]
  have hq := Flow.markPrice_pos F.ratio.property
  have hc := F.cost_pos
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right u.le_one
      (zero_le_one.trans (Flow.expense_nonneg _ _)))) (by positivity)

omit [Fintype κ] in
theorem rung (F : Frame κ) (n : ℕ) :
    exp (log 2*((n-1:ℕ):ℝ)) ≤ |F.rung n| := by
  cases n with
  | zero => simp [Frame.rung]
  | succ n =>
    rw [Nat.add_sub_cancel,mul_comm,Real.exp_natCast_mul,Real.exp_log two_pos,Frame.rung]
    exact (le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) n)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ F.ratio_ge))).trans (le_abs_self _)

omit [Fintype κ] in
theorem bridge_fee (hp : F.Paid N F.bound) (hA : 0 ≤ A)
    (h : ∀ i j, testNorm k 1 (f (F.bridge i j n)) ≤ F.fee (F.bridge i j n)*A) (i j : κ) :
    exp (log 2*((n-1:ℕ):ℝ)) * testNorm k 1 (bridgeMatrix F f n i j) ≤
      Reconcile.Projection.total F * A := by
  rw [bridgeMatrix,Matrix.of_apply]
  refine (mul_le_mul_of_nonneg_left (map_sum_le_sum ..) (Real.exp_pos _).le).trans ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (F.bound*A) ?_).trans_eq ?_
  · rintro ⟨d,e⟩ _
    rw [Algebra.smul_def]
    refine (mul_le_mul_of_nonneg_left (TreeJet.scaled ..) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc]
    have he : exp (log 2*((n-1:ℕ):ℝ)) * |F.ends.left i d * F.ends.right j e| ≤
        |F.rung n * (F.ends.left i d * F.ends.right j e)| := by
      rw [abs_mul (F.rung n)]
      exact mul_le_mul_of_nonneg_right (rung F n) (abs_nonneg _)
    refine (mul_le_mul he (h d e) (apply_nonneg ..) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp.bridge d e i j n) hA
  rw [card_univ,nsmul_eq_mul,Reconcile.Projection.total,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
