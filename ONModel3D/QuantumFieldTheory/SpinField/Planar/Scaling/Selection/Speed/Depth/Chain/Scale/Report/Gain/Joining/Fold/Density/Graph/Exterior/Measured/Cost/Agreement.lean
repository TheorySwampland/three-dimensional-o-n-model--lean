module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Restrict.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Accurate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Permit a distinct completion for each normalized ladder and each vacuum chain. Agreement on short words removes the completions from the measured coefficient matrices. -/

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


open Reconcile.Dynamic (state dual)
open Reconcile.Endpoint (length)

variable [DecidableEq κ] {f : Flow.Family → Direction}

def Matches (F : Frame κ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (k : ℕ) (Z : ℝ) (f : Flow.Family → Direction) (v : Flow.Family) : Prop :=
  ∃ (O : Multiset Flow.Mark.Leg → Prop) (L' : Space Direction →ₗ[Direction] Direction),
    Measure.Agrees L L' O (2*length F) ∧
      testNorm k 1 (L' (state b L' (dual b L') F v) - f v) ≤ Z

structure Recorded (F : Frame κ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (g : Sphere) (k T : ℕ) (Z : ℝ) (f : Flow.Family → Direction) : Prop where
  marked : ∀ n ≤ T, ∀ i j, Matches F b (Gram.localize L g) k Z f (F.bridge i j n)
  empty : ∀ n < T, ∀ i, Matches F b (Gram.localize L g) k Z f (F.vacantChain i n)

variable (he : F.ends = b.ends) (hf : Fit F) (hp : Flow.Slot.Placement F (1/3))
    (h : Recorded F b L g k T Z f) (hz : 0 ≤ Z)

include he hf hz

theorem zero_pair
    (h : ∀ i j, Matches F b (Gram.localize L g) k Z f (F.bridge i j 0)) :
    Entries (testNorm k 1) (Reconcile.Dynamic.pairing b L g - bridgeMatrix F f 0)
      (weight F^2*Z) := by
  rw [gram he hf]
  apply difference hz
  intro i j
  obtain ⟨_,_,ha,hv⟩ := h i j
  rw [Restrict.direct ha hf b] at hv
  exact hv

include hp h

theorem Recorded.ladder (hn : n ≤ T) :
    Entries (testNorm k 1) (bridgeMatrix F (reading F b L g) n - bridgeMatrix F f n)
      (weight F^2*Z) := by
  apply difference hz
  intro i j
  obtain ⟨_,_,ha,hv⟩ := h.marked n hn i j
  rw [Restrict.ladder he ha hf hp] at hv
  exact hv

theorem Recorded.vacant (hn : n < T) (i : κ) (j : Fin 1) :
    testNorm k 1 ((hollow F b L (dual b L) g n - vacuum F f n) i j) ≤ weight F*Z := by
  rw [hollow_at he hf hp]
  apply hollow_error hz
  intro d
  obtain ⟨_,_,ha,hv⟩ := h.empty n hn d
  rw [Frame.vacantChain,Restrict.empty he ha hf hp (g := Frame.unit)
    ⟨0,(zpow_zero _).symm⟩] at hv
  exact hv

omit hp in
theorem Recorded.pair :
    Entries (testNorm k 1) (Reconcile.Dynamic.pairing b L g - bridgeMatrix F f 0)
      (weight F^2*Z) :=
  zero_pair he hf hz (h.marked 0 (Nat.zero_le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
