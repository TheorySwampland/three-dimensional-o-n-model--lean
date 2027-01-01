module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Actual

/-! Charge the packet norm on a common disk. The top region is fixed before the height and the input are chosen. -/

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


open Calibration.High.Interpret (Stamp)
variable {Ξ : Type*} {l : Filter Ξ} {x : Ξ → ℝ}
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hd : (width m:ℝ) = X₀.F.ratio.val^(a+n))
    (hx : Tendsto x l (𝓝[≠] 0))
    (hp₀ : ∀ᶠ i in l, ∃ p : Stamp X₀.h X₀.m.a X₀.o (curve (x i)), Mark.Similar p.L)
    (hw₀ : ∀ j < N, ∀ i, i ∈ U (j+1) ↔ Block.index 0 m i ∈ U (j+2))

local notation "sample₀" => Start.Transfer.RealArc.sample X₀.F X₀.o η curve

include h₀ ha in
theorem prices (he : ε ≤ Z.radius) (hr : ε ≤ ρ) (hρ : 0 < ρ) (hs : ρ < Y.disk) :
    ∀ᶠ N in atTop, ∀ c W₀, ∀ V : Finset (Finset Site), ∀ hV : Packet H V, V ≠ ∅ →
      Register.support V ⊆ W → ∀ t ∈ ball (0:ℂ) ε,
      ‖last Y Z c W₀ N hV t‖ ≤
        ∏ X ∈ V, lastCost (16*Y.costBound) (2*((q^2)⁻¹/ρ)) N t X := by
  filter_upwards [Stack.budget X₀.F r η Z.bound W] with N hn c W₀ V hV hv hW t ht
  refine Stack.pay g η hV hv ?_ (fun X hX => ?_)
  · have hp : 0 ≤ Stack.overhead X₀.F r η (Register.support V) :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (Z.bounded t (ball_subset_ball he ht)) hp).trans (hn _ hW)
  exact Shield.Order.actual Y c W₀ N h₀ ha hρ hs N le_rfl (hV.connected X hX).1
    ((mem_ball_zero_iff.mp ht).le.trans hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
