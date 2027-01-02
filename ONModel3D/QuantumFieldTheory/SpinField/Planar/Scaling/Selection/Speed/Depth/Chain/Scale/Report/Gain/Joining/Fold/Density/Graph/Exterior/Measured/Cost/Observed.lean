module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Bridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Each of the two coefficient rows is a normalized reading of the same local functional. Keep the law on the original field, including its displacement and clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Flow.Joint.Density (bridgeMatrix)
open Meet.Graph (Entries)
open Real (exp log)
open scoped Classical Matrix Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n T : ℕ} {A B Z R δ ε : ℝ}
    {b : Book κ} {g : Sphere}
    {L : Space Direction →ₗ[Direction] Direction} {G : Sphere → Matrix κ κ Direction}
    {U : Sphere → Space Direction →ₗ[Direction] Direction}


open Reconcile.Dynamic (state dual pairing)
variable [DecidableEq κ] {N : Tuning κ}

def reading (F : Frame κ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (g : Sphere) : Flow.Family → Direction :=
  let R := Gram.localize L g
  R ∘ state b R (dual b R) F

variable (he : F.ends = b.ends) (hf : Fit F) (hp : Flow.Slot.Placement F (1/3))
include he hf

theorem gram (g : Sphere) :
    pairing b L g = bridgeMatrix F (reading F b L g) 0 :=
  Gram.pair b L g he hf

include hp

theorem bridge_at (g : Sphere) (n : ℕ) :
    bridge F b L (dual b L) g n = bridgeMatrix F (reading F b L g) (n+1) := by
  rw [← Gram.core b L g F n]
  ext i j : 1
  rw [bridge_read b _ _ hf hp he (g := Frame.unit) ⟨0,(zpow_zero _).symm⟩,bridgeMatrix,
    Matrix.of_apply]
  rfl

theorem hollow_at (g : Sphere) (n : ℕ) :
    hollow F b L (dual b L) g n = vacuum F (reading F b L g) n := by
  rw [← Gram.empty b L g F n]
  ext i j : 1
  rw [hollow_read b _ _ hf hp he (g := Frame.unit) ⟨0,(zpow_zero _).symm⟩,vacuum,
    Matrix.of_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
