module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary.Start

/-! On the real axis, restore the actual zero-price seed and the stopped seed on every connected component, including the empty graph. -/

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

theorem unmarked (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ t : ℝ in 𝓝 0, X₀.F.diagram.level η empty * sample₀ t empty = 1 := by
  filter_upwards [Stack.matched η ha h₀] with t ht
  refine (ht empty).trans ?_
  rw [Flow.value,ite_eq_left (show empty.1 = 0 from rfl)]

theorem charged_real (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ V, ∀ hV : Packet H V,
      charged Y Z c W N t (Register.support V) =
        ↑(Stack.read g η hV (sample₀ t) (line q (Y.array (stop N) t (c,some W) 0))) := by
  filter_upwards [unmarked h₀ ha,curve_real Y.branch (c,some W) (stop N) 0] with t hv he V hV
  exact Stack.table_real g η hV Z q _ hv he

theorem free_real (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ c W V, ∀ hV : Packet H V,
      free Y Z c W t (Register.support V) =
        ↑(Stack.read g η hV (sample₀ t) (line q (localSeed X₀ z g o hp.one (c,some W) t 0))) := by
  filter_upwards [unmarked h₀ ha,Stack.free_real Y.branch] with t hv he c W V hV
  exact Stack.table_real g η hV Z q _ hv (he _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
