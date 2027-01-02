module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Pressure.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary.Axis

/-! The denominator of the stopped charged table agrees exactly with the real board on the common disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


open Finset Metric Turn.Draw.Local
open Acceleration.Scalar (Hull)
open Acceleration.Register (Packet)
open Shield.Final.Frozen (Row line)
open Translation.Packet (labels packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable (Y : Panel X₀ z g o hp curve M P D)
    (Z : Stack.Window (Start.Transfer.RealArc.sample X₀.F X₀.o η curve))
    (c : Inputs o) (W : Finset Site) (N : ℕ)
    {V : Finset (Finset Site)} {U : ℕ → Finset Site} {ρ ε : ℝ}


open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)

local notation "sample₀" => Start.Transfer.RealArc.sample X₀.F X₀.o η curve

open Calibration.Parent (Length Entries)
open Precision.Circuit.Board (start_total)
open Precision.Circuit.Exterior (Reading)
open Letter.Period.Magnetic

variable (l : Length X₀.F u r δ)
    (A₀ : Entries A X₀.F (r*(1/2+δ)) r) (U : A → Slot.Mass X₀.F u) (pad : A)
    {B : X₀.F.Tables} {t : ℝ}
    {Q₀ : Support.Space X₀.F (r*(1/2+δ)) r W →L[ℝ] ℝ}

local notation "f₀" => Flow.value X₀.F.cost X₀.F.period_pos B η.width
local notation "x₀" => line q (Y.array (stop N) t (c,some W) 0)

include pad in
theorem total_charged (ht : |t| < Y.disk)
    (hv : Stack.Matches X₀.F η (sample₀ t) f₀) (hq : Reading η B Placement.empty Q₀)
    (hw : ∑ a, U a = Letter.Period.Magnetic.Report.vacuum X₀.F u η)
    (hx : ∀ X ∈ Precision.Circuit.labels H W,
      Bundle.extend X₀.F r g.room X (∑ a, A₀ X a) = x₀ X) :
    Normalize.total W (charged Y Z c W N) t =
      ↑(Precision.Circuit.Board.read g l η (empty_subset W) (Precision.Circuit.Board.start A X₀.F (r*(1/2+δ)) r η) A₀ U Q₀ (fun _ => 1)) := by
  have hb : (t:ℂ) ∈ ball (0:ℂ) Y.disk := by
    simpa only [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using ht
  have hv₀ : X₀.F.diagram.level η empty * sample₀ t empty = 1 := by
    refine (hv empty).trans ?_
    rw [Flow.value,ite_eq_left (show empty.1 = 0 from rfl)]
  have he : curveAt Y.branch (c,some W) (stop N) 0 t =
      Scalar.embed _ (Y.array (stop N) t (c,some W) 0) := by
    rw [curveAt,← (Y.branch.curve.recover hb (stop N)).2,Scalar.extend_embed]
    rfl
  refine start_total g η l A₀ U pad (x₀) hv hq hw hx ?_
  intro P₀ hP
  exact Stack.table_real g η hP Z q _ hv₀ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
