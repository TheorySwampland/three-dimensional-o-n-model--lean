module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Support

/-! Both microscopic tables use the same magnetic curve and the same insertion operator. Only the menu changes. -/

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


def charged :=
  Stack.table g η Z q (curveAt Y.branch (c,some W) (stop N) 0)

def free :=
  Stack.table g η Z q (Stack.freeAt Y.branch (c,some W))

theorem charged_empty (t : ℂ) : charged Y Z c W N t ∅ = 1 :=
  Stack.table_empty ..

theorem free_empty (t : ℂ) : free Y Z c W t ∅ = 1 :=
  Stack.table_empty ..

theorem charged_regular (he : ε ≤ Z.radius) (hr : ε ≤ ρ) (hs : ρ < Y.disk)
    {t : ℂ} (ht : t ∈ ball (0:ℂ) ε) :
    Reversal.Local t W (charged Y Z c W N) :=
  Stack.table_regular g η Z q _ (ball_subset_ball he ht)
    (curve_regular Y.branch (c,some W) (stop N) 0 hs t
      (ball_subset_closedBall (ball_subset_ball hr ht))) W

theorem free_radius : ∃ ε > (0:ℝ), ε ≤ Z.radius ∧
    ∀ c W, ∀ t ∈ ball (0:ℂ) ε, Reversal.Local t W (free Y Z c W) := by
  obtain ⟨δ,hδ,hd⟩ := Stack.free_radius Y.branch
  refine ⟨min δ Z.radius,lt_min hδ Z.positive,min_le_right ..,fun c W t ht => ?_⟩
  exact Stack.table_regular g η Z q _ (ball_subset_ball (min_le_right ..) ht)
    (hd _ t (ball_subset_ball (min_le_left ..) ht)) W

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
