module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Read both finite matrices before applying the inverse. Each slot is evaluated on an actual family, so a common word error gives a common bound on the whole matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Joint.Density (bridgeMatrix)
open Meet.Graph (Entries)
open Real (exp log)
open scoped Classical Matrix Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n T : ℕ} {A B Z R δ ε : ℝ}


def vacuum (F : Frame κ) (f : Flow.Family → Direction) (n : ℕ) : Matrix κ (Fin 1) Direction :=
  Matrix.of fun i _ => ∑ d, F.ends.left i d • f (F.vacantChain d n)

variable {f y : Flow.Family → Direction}

theorem bounded (hA : 0 ≤ A)
    (h : ∀ i j, testNorm k 1 (f (F.bridge i j n)) ≤ A) :
    Entries (testNorm k 1) (bridgeMatrix F f n) (weight F^2*A) :=
  fun i j => weighted (both F i j) hA (fun d => h d.1 d.2)

theorem difference (hA : 0 ≤ A)
    (h : ∀ i j, testNorm k 1 (f (F.bridge i j n) - y (F.bridge i j n)) ≤ A) :
    Entries (testNorm k 1) (bridgeMatrix F f n - bridgeMatrix F y n) (weight F^2*A) := by
  intro i j
  simp only [Matrix.sub_apply,bridgeMatrix,Matrix.of_apply,← sum_sub_distrib,← smul_sub]
  exact weighted (both F i j) hA (fun d => h d.1 d.2)

theorem hollow_bound (hA : 0 ≤ A) (h : ∀ i, testNorm k 1 (f (F.vacantChain i n)) ≤ A)
    (i : κ) (j : Fin 1) :
    testNorm k 1 (vacuum F f n i j) ≤ weight F*A :=
  weighted (left F i) hA h

theorem hollow_error (hA : 0 ≤ A)
    (h : ∀ d, testNorm k 1 (f (F.vacantChain d n) - y (F.vacantChain d n)) ≤ A)
    (i : κ) (j : Fin 1) :
    testNorm k 1 ((vacuum F f n - vacuum F y n) i j) ≤ weight F*A := by
  simp only [Matrix.sub_apply,vacuum,Matrix.of_apply,← sum_sub_distrib,← smul_sub]
  exact weighted (left F i) hA h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
