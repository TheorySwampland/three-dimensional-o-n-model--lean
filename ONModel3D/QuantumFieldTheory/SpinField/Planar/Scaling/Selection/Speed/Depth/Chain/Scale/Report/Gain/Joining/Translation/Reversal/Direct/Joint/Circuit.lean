module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Same
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Screen

/-! A printed real table fills both packet identities at once, independently of the region and the stopping depth. -/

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


open Network.Eliminate (low)
open Translation.Packet (mem_packets)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Start.Transfer.RealArc (sample)
open Calibration.High (Supply)
open Calibration.High.Interpret (Stamp)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η}
    {X₀ : Supply κ Q Δ p d u η} (g : Scheme X₀.F u r H δ m a)
    {v : Table.Map X₀.F.Tone} {y : Stack.Tape}
    {curve : ℝ → Table.Map X₀.F.Tone}
    (hw : (width m:ℝ) = X₀.F.ratio.val^(a+n))

local notation "V₀" => Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o η.width v) η.width

include hw

theorem pointwise (hs : Sockets X₀ v) (hv : Stack.Matches X₀.F η y V₀)
    (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant X₀.F V₀) (U : ℕ → Finset Site) (N : ℕ) :
    Pointwise g η (X₀.arc n v) U N (fun _ => Stack.readings g η y) := by
  constructor
  · intro j hj T ht
    rw [Stack.readings_eq g η (mem_packets.mp ht).2]
    exact Stack.realized g η _ y
  intro j hj T ht c w
  have hh := (mem_packets.mp ht).2
  rw [Stack.readings_eq g η hh,Stack.readings_eq g η (Shield.Final.Fair.packet g.geometry hh c)]
  exact same hh c g hw hs hv hi w

theorem printed (ha : AnalyticAt ℝ curve 0) (h₀ : curve 0 = X₀.base) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Stamp X₀.h X₀.m.a X₀.o (curve t), Mark.Similar p.L →
      ∀ U N, Pointwise g η (X₀.arc n (curve t)) U N
        (fun _ => Stack.readings g η (Start.Transfer.RealArc.sample X₀.F X₀.o η curve t)) := by
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [ht.eventually (sockets X₀),Stack.matched η ha h₀] with t hs hv p hp
  exact pointwise g hw (hs p) hv (Calibration.Gap.invariant p hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
