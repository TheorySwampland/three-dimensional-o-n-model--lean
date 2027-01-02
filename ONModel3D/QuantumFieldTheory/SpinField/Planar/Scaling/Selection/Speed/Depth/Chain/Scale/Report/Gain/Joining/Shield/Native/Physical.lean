module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Compatible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Circuit

/-! Every sufficiently near actual stamp supplies both parts of the frozen experiment, uniformly in the prefix and the initial measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber)
open Acceleration.Register (Packet fine width_real)
open Acceleration.Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (index width)
open Fair (SlotIndex append)
open Direct (Route Delivered parent)
open Translation.Packet (outside packets mem_packets)
open Precision.Circuit.Prune.Display (step)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m j k N : ℕ} {L : Finset SlotIndex}
    {M₀ M B Z : Finset Site} {U : ℕ → Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid act)
open Translation.Reversal.Direct
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Function (update update_self update_of_ne)
open Turn.Draw (Choice assemble)
open Slot (Mass)
open Filter
open scoped Topology

variable {η : Wide} {v : Stack.Tape} {V : Flow.Family → ℝ}
    {S D : Finset (Finset Site)} {n : ℕ}
    {P : Slot.Mass F u →L[ℝ] Slot.Mass F u}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

open Network.Eliminate (low)
open Calibration.High.Interpret (Stamp)
open Acceleration.Start.Transfer.RealArc (sample)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ d : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)]
    {X₀ : Calibration.High.Supply κ Q Δ p₀ d u η}
    (g₀ : Scheme X₀.F u r H δ m a)
    {x : ℝ → Table.Map X₀.F.Tone}
    (hw : (width m:ℝ) = X₀.F.ratio.val^(a+n))

def physical (N : ℕ) (x : ℝ → Table.Map X₀.F.Tone) (t : ℝ)
    (z : Space X₀.F u r M₀) :=
  experiment g₀ η N (Acceleration.Start.Transfer.RealArc.sample X₀.F X₀.o η x t) z

include hw in
theorem actual (ha : AnalyticAt ℝ x 0) (h₀ : x 0 = X₀.base) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Stamp X₀.h X₀.m.a X₀.o (x t), Mark.Similar p.L →
      ∀ (U : ℕ → Finset Site) (N : ℕ) (M₀ : Finset Site) (z : Space X₀.F u r M₀),
        Measured X₀.F u r m H U M₀ N (physical g₀ N x t z) ∧
        Compatible g₀ η (X₀.arc n (x t)) U M₀ N (physical g₀ N x t z) := by
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [ht.eventually (Joint.sockets X₀),Stack.matched η ha h₀] with t hs hv p hp U N M₀ z
  exact ⟨measurement g₀ η N _ z U,
    compatible g₀ hw (hs p) hv (Calibration.Gap.invariant p hp) U N z⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
