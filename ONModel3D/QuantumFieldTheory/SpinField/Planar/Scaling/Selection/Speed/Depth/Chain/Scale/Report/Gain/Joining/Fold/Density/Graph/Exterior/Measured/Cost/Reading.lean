module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Load
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pay for the unshifted matrix entries of each layer on the full measured jet. This keeps one common geometric exponent for the two endpoint rows. -/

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
theorem scaled_bridge (hp : F.Paid N F.bound) (hA : 0 ≤ A)
    (h : ∀ i j, testNorm k 1 (f (F.bridge i j n)) ≤ F.fee (F.bridge i j n)*A) (i j : κ) :
    testNorm k 1 (bridgeMatrix F f n i j) ≤
      Reconcile.Projection.total F * A / exp (log 2*((n-1:ℕ):ℝ)) := by
  rw [le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact bridge_fee hp hA h i j

theorem scaled_vacuum (hp : F.Paid N F.bound) (hA : 0 ≤ A)
    (h : ∀ d, testNorm k 1 (f (F.vacantChain d n)) ≤ F.fee (F.vacantChain d n)*A)
    (i : κ) (j : Fin 1) :
    testNorm k 1 (vacuum F f n i j) ≤
      weight F * F.bound * A / exp (log 2*n) := by
  have ht (d) : testNorm k 1 (f (F.vacantChain d n)) ≤ F.bound*A/exp (log 2*n) := by
    rw [le_div_iff₀ (Real.exp_pos _),mul_comm]
    refine (mul_le_mul (Control.geometric F n) (h d) (apply_nonneg ..) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp.vacuum d n) hA
  have hv := F.bound_nonneg
  refine (hollow_bound (by positivity) ht i j).trans_eq ?_
  rw [← mul_div_assoc,← mul_assoc]

def factor (F : Frame κ) :=
  max (Reconcile.Projection.total F) (weight F*F.bound)

theorem factor_nonneg (F : Frame κ) : 0 ≤ factor F :=
  (Reconcile.Projection.total_nonneg F).trans (le_max_left ..)

theorem entrance {W : ℝ} (hδ : δ ≤ log 2)
    (hc : factor F * exp W ≤ exp A)
    (he : Z ≤ Reconcile.Projection.total F * exp W / exp (log 2*n)) :
    Z ≤ exp (A-δ*n) := by
  rw [Real.exp_sub]
  exact he.trans (div_le_div₀ (Real.exp_pos _).le
    ((mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le).trans hc)
    (Real.exp_pos _) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))))

theorem exit {W : ℝ} (hδ : δ ≤ log 2)
    (hc : factor F * exp W ≤ exp A)
    (he : Z ≤ weight F * F.bound * exp W / exp (log 2*n)) :
    Z ≤ exp (A-δ*n) := by
  rw [Real.exp_sub]
  exact he.trans (div_le_div₀ (Real.exp_pos _).le
    ((mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le).trans hc)
    (Real.exp_pos _) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
