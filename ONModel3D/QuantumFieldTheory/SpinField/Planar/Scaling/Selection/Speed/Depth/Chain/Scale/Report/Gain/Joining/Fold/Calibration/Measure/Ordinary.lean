module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Control
import Mathlib.Tactic.Positivity

/-! Fix the small disk and test the ordinary terminal on the same depth, panel input, and moving physical curve. -/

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
    {o : Acceleration.Euclidean.Program X₀.F r H δ η θ C}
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
    {ρ ε : ℝ}


open Calibration.High.Interpret (Stamp)
variable {Ξ : Type*} {l : Filter Ξ} {x : Ξ → ℝ}
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hd : (width m:ℝ) = X₀.F.ratio.val^(a+n))
    (hx : Tendsto x l (𝓝[≠] 0))
    (hp₀ : ∀ᶠ i in l, ∃ p : Stamp X₀.h X₀.m.a X₀.o (curve (x i)), Mark.Similar p.L)

open Normalize (Restores)
open Translation.Packet (capacity)
open Reference
open Real (log)
variable [l.NeBot] {A₁ : Type} [MeasurableSpace A₁] {D₀ : ℕ} {κ₄ : ℝ}

include h₀ ha hd hx hp₀ in
theorem room (hε : 0 < ε) (he : ε ≤ Z.radius) (hr : ε ≤ ρ) (hs : ρ < Y.disk)
    (hD : 0 < D₀) (hprep : CanPrepare A₁ m H (16*Y.costBound) (2*((q^2)⁻¹/ρ)) κ₄ D₀ ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (c : Inputs o) (V : Tilt A₁),
      V.zone = box (Joining.Experiment.reach m (D₀*n) 1) →
      let G := charged Y Z c V.zone (D₀*n)
      ∀ t ∈ ball (0:ℂ) ε, Local t V.zone G ∧
        ∀ g, Restores V.zone t G g →
          Prepared m H (domain m (D₀*n)) (D₀*n) V t g
            (16*Y.costBound) (2*((q^2)⁻¹/ρ)) κ₄ (log 2/4) := by
  have ht : Tendsto (fun n : ℕ => D₀*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hD) tendsto_id
  have hu := terminal Y Z (box 1) h₀ ha hd hx hp₀ hε he hr hs
  filter_upwards [ht.eventually hu,hprep.2] with n hn hpr c V hv
  intro G t ht'
  refine ⟨charged_regular Y Z c V.zone (D₀*n) he hr hs ht',?_⟩
  refine hpr V hv t ht' G (charged_empty ..) ?_
  have hzone := (domain_zero m (D₀*n)).trans hv.symm
  have hx' := hn c (domain m (D₀*n)) (fun _ hj => domain_child hj)
    (by rw [domain_last]) t ht'
  rw [hzone] at hx'
  exact hx'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
