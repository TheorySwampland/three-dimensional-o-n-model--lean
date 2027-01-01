module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Circuit

/-! Compare the actual sampled real relays and the printed top graph along the same accumulating family. -/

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

def last (hV : Packet H V) (t : ℂ) :=
  Stack.output g η hV q (curveAt Y.branch (c,some W) (stop N) N t) (Z.field t)

theorem last_regular (hV : Packet H V) (he : ε ≤ Z.radius) (hr : ε ≤ ρ) (hs : ρ < Y.disk)
    {t : ℂ} (ht : t ∈ ball (0:ℂ) ε) :
    AnalyticAt ℂ (last Y Z c W N hV) t :=
  Stack.output_regular g η hV q
    (curve_regular Y.branch (c,some W) (stop N) N hs t
      (ball_subset_closedBall (ball_subset_ball hr ht)))
    (Z.regular _ (ball_subset_ball he ht))

include h₀ ha hd hx hp₀ hw₀ in
theorem observed (hV : V ∈ packets H (labels H U (N+1))) :
    ∀ᶠ i in l, relay m H U (charged Y Z c (U 1) N (x i)) N V =
      last Y Z c (U 1) N (mem_packets.mp hV).2 (x i) := by
  have ht := hx.mono_right nhdsWithin_le_nhds
  filter_upwards [hp₀,ht.eventually (Joint.printed g hd ha h₀),
    ht.eventually (Y.prefixes h₀ ha),ht.eventually (charged_real Y Z c (U 1) N h₀ ha),
    ht.eventually (curve_real Y.branch (c,some (U 1)) (stop N) N)] with i hp₁ hp₂ hp₃ hp₄ hp₅
  obtain ⟨p,hp⟩ := hp₁
  have hstep := hp₂ p hp U N
  have hbase (T : Finset (Finset Site)) (ht : T ∈ packets H (labels H U 1)) :
      charged Y Z c (U 1) N (x i) (Register.support T) =
        ↑(Stack.readings g η (sample₀ (x i)) T
          (line q (Y.array (stop N) (x i) (c,some (U 1)) 0))) := by
    rw [Stack.readings_eq g η (mem_packets.mp ht).2]
    exact hp₄ _ _
  refine (physical Y c (hp₃ _ _ _) hw₀ hstep hbase le_rfl hV).trans ?_
  rw [last,hp₅,Z.real,Stack.output_real,Stack.readings_eq g η (mem_packets.mp hV).2]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
