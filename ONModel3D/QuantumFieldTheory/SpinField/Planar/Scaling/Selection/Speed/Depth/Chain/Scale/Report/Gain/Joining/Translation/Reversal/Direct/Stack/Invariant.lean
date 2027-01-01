module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Screen

/-! Permuting the nodes of a measured support leaves the actual restored sample unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Finset Filter Metric Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet support subset_support)
open Acceleration.Cluster (Scheme site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (stack)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m : ℕ}
    {X : Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H T)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Shield.Final.Frozen (Row)
open Acceleration.Start (drop damp includeCell)
variable {I Z : Type} {b : Wide} {W : Finset Site} {u₀ : ℝ}
    (hη : η.val ≤ b.val) (hu : u₀ ≤ u)
    (x : Row F u r) (hX : Register.support T ⊆ W)

local notation "sample₀" => Start.Transfer.RealArc.sample

open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Network.Eliminate (low)
open Calibration.High.Interpret (Stamp)

theorem symmetric {v : Tape} {V : Flow.Family → ℝ} (hv : Matches F η v V)
    (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V) (W : Finset Site) :
    Symmetric η (project g η W v) := by
  intro w z he
  have h₁ (w : Fiber F u r W) :
      Slot.price F η.val w.val * project g η W v w = V w.val :=
    (Arc.change_value g.protect (g.small.le.trans (by norm_num)) le_rfl _ _).trans (hv _)
  rw [h₁,h₁]
  exact Joint.same_nodes hi ⟨w.property.1,w.property.2.1⟩ ⟨z.property.1,z.property.2.1⟩ he

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η}
    {X₀ : Calibration.High.Supply κ Q Δ p d u η}
    (g₀ : Scheme X₀.F u r H δ m a)
    {curve : ℝ → Table.Map X₀.F.Tone}

theorem permutes (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Stamp X₀.h X₀.m.a X₀.o (curve t), Mark.Similar p.L →
      ∀ W, Symmetric η (project g₀ η W (sample₀ X₀.F X₀.o η curve t)) := by
  filter_upwards [matched η ha h₀] with t hv p hp
  exact symmetric g₀ η hv (Calibration.Gap.invariant p hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
