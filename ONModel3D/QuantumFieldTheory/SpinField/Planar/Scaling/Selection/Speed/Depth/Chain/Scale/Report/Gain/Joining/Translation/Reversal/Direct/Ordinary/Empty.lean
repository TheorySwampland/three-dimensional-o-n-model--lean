module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Sampled

/-! The fixed free table has exactly one nonzero contribution at the origin, independently of the enclosing box. -/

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


open Normalize (total)
open Translation.Reversal (split_packet support_split)

theorem free_zero (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (X : Finset Site) (hX : X ≠ ∅) :
    free Y Z c W 0 X = 0 := by
  have hh := split_packet g.geometry.positive.le X
  have hn : Reversal.split H X ≠ ∅ := by
    intro he
    apply hX
    rw [← support_split H X,he]
    simp [Register.support]
  have hx := (free_real Y Z h₀ ha).self_of_nhds c W _ hh
  rw [support_split,Complex.ofReal_zero,local_base] at hx
  rw [hx,Complex.ofReal_eq_zero,Stack.read]
  apply ContinuousMultilinearMap.map_coord_zero _ ⟨0,card_pos.mpr (ne_empty_iff_nonempty.mp hn)⟩
  exact map_zero _

theorem free_total (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    total W (free Y Z c W) 0 = 1 := by
  rw [Normalize.total,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset W))]
  · exact free_empty ..
  exact fun X _ => free_zero Y Z c W h₀ ha X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
