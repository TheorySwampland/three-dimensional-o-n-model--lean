module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Literal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Exposure

/-! Realize every marked child choice by an exact equality of the physical table on that packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet Isolated anchor)
open Acceleration.Cluster (Scheme site castMap)
open Shield.Final.Frozen (Row points)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update_self update_of_ne)
open Slot (Mass)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m n : ℕ}
    {X Y : Finset Site} {D S T : Finset (Finset Site)} {i : Site}
    (η : Wide) {f : Row F u r → ℝ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Scaling.Selection.Letter.Period.Magnetic.Placement (stack translate)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid stack_mem)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Shield.Final.Frozen (returnAt at_anchor adapt rows)
open Mark.Tree (nodes mem_nodes)
open Turn.Draw (Choice choices mem_choices assemble)

variable (g : Scheme F u r H δ m a) (w : ∀ X, Fiber F u r X)
    (h : Packet H D) (hT : Packet H T) (c : Choice m H S T)

local notation "Id₀" => (ContinuousLinearMap.id ℝ (Mass F u))

open QFTInfra.Foundation (radius)
open Acceleration.Register (fine)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant act Clear)
open Slot (scale)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (shrink shrink_point reduced)

variable {γ : ℝ} (B : Slot.Room F u η γ)
    (hw : (width m:ℝ) = F.ratio.val^(a+n))

include hw in
theorem literal {v : Stack.Tape} {V : Flow.Family → ℝ} (hv : Stack.Matches F η v V)
    (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V) :
    raw η g hT c v (change m H (assemble c) (shrink B n) (points η w)) =
      Stack.read g η (Shield.Final.Fair.packet g.geometry hT c) v (points η w) := by
  have hD := Shield.Final.Fair.packet g.geometry hT c
  have hc := Stack.combined_carrier g hD w
  rw [timed_points,raw_points η g _ hT c hv hi,Stack.matched_points g η _ hv]
  apply Eq.symm
  refine hi (0,scale F (a+n)) _ _ ⟨hc.1,hc.2.1⟩ (valid g _ hD) ?_
  rw [timed_graph η w hD B hw]
  exact (Scaling.Selection.Letter.Period.Magnetic.Initial.Place.nodes (0,scale F (a+n)) (Stack.combined hD w)).symm

open Network.Eliminate (low)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η}
    {X₀ : Calibration.High.Supply κ Q Δ p d u η}
    (g₀ : Scheme X₀.F u r H δ m a)
    {v : Table.Map X₀.F.Tone} {y : Stack.Tape}

local notation "V₀" => Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o η.width v) η.width

theorem same (hw : (width m:ℝ) = X₀.F.ratio.val^(a+n))
    (hs : Sockets X₀ v) (hv : Stack.Matches X₀.F η y V₀) (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant X₀.F V₀)
    (w : ∀ X, Fiber X₀.F u r X) :
    Stack.read g₀ η hT y (rows g₀ η (X₀.arc n v) c (points η w)) =
      Stack.read g₀ η (Shield.Final.Fair.packet g₀.geometry hT c) y (points η w) := by
  rw [rows_change η g₀ hT c (X₀.arc n v)]
  exact (hs.all (raw_test η g₀ hT c y)
    (exposure η g₀ hT c X₀.h.fit X₀.h.lower hv hi) n _).trans
    (literal η g₀ w hT c X₀.h hw hv hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
