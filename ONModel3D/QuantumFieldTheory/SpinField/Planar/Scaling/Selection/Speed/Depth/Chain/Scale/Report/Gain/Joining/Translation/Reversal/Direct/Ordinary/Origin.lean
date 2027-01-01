module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Window

/-! At the common origin the stopped vector and the free vector are both zero. This determines the charged partition before dividing by it. -/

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

theorem same_zero (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    charged Y Z c W N 0 = free Y Z c W 0 := by
  have hb := ((Y.prefixes h₀ ha).self_of_nhds c W N).solve.2 0
  rw [norm_zero,mul_zero,zero_mul] at hb
  have hz := norm_le_zero_iff.mp hb
  funext X
  have hh := split_packet g.geometry.positive.le X
  have hx := (free_real Y Z h₀ ha).self_of_nhds c W _ hh
  have hy := (charged_real Y Z c W N h₀ ha).self_of_nhds _ hh
  rw [support_split,Complex.ofReal_zero,local_base] at hx
  rw [support_split,Complex.ofReal_zero,hz] at hy
  exact hy.trans hx.symm

theorem charged_zero (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (X : Finset Site) (hX : X ≠ ∅) :
    charged Y Z c W N 0 X = 0 := by
  rw [same_zero Y Z c W N h₀ ha]
  exact free_zero Y Z c W h₀ ha X hX

theorem charged_total (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    total W (charged Y Z c W N) 0 = 1 := by
  rw [Normalize.total,same_zero Y Z c W N h₀ ha]
  exact free_total Y Z c W h₀ ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
