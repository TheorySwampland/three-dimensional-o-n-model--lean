module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Source

/-! Use the actual neighboring layers and their measured difference on the same smaller panel for the two polynomial trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Bridge (Calibration)
open scoped Classical Chain.Scale.Nearby Topology

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {st : Stationary V}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Actual.Update.Layers A}
    (C : Calibration hν ε δ M st l w Z hκ r f)

open Meet.Trajectory (Position)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (spreadLayers valid_along)
open Actual.Residual (view unitScale)
open Actual.Stream (difference)
open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)
open Actual.Update (Layers)

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "P" => (fun s => layers Z (s+1))
local notation "Q₀" => layers Z
local notation "α" => Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1
local notation "y₀" => unitScale (Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1)

variable (μ : Schedule) (i : Position l (Actual.size st.coordinates.detector
  (fun s => layers Z (s+1)) (layers Z) w 1))

local notation "j₀" => now i.val
local notation "j₁" => thenAt i.val
local notation "S₀" => smaller C.S (now i.val) (thenAt i.val)
local notation "P₁" => view i.val (fun s => layers Z (s+1))
local notation "Q₁" => view i.val (layers Z)
local notation "Sₙ" => (fun s => le_min (C.geometry.floor (now i.val s))
  (C.geometry.floor (thenAt i.val s)))

theorem input [FiniteDimensional ℝ (Modes V)] :
    Actual.Stream.Data ν δ V.interior V.U.letter r μ hκ l y₀ (p := P₁) (q := Q₁)
      (fun _ => C.hz _) (fun _ => C.hz _) (fun _ => C.hh _)
      (view i.val (difference V.U.letter P Q₀ (fun s => spreadLayers f (s+1))
        (spreadLayers f))) D₀ C.W.sites (S := S₀) Sₙ := by
  let : CompleteSpace (Modes V) := FiniteDimensional.completeSpace ℝ _
  have hd := C.data μ
  obtain ⟨_,⟨_,hε,start⟩,_,hδ,exchange⟩ := C.traced.strong.admits
  have hv := valid_along hd.valid C.axis.speed C.axis.reserve le_rfl hd.order
  have hb := hd.backing.moving C.axis.speed C.axis.reserve le_rfl hd.order 0
  have hc := hd.backing.along C.axis.speed C.axis.reserve le_rfl hd.order
  have hp := hd.backing.moving C.axis.speed C.axis.reserve le_rfl hd.order 1
  have source := exchange.source hd.kernel hd.respects hd.small hδ hp hb hc
  have h := linked C
  have ho := start C.W hε hd.available C.omitted C.positive C.axis.speed
    C.axis.reserve le_rfl hd.order h source
  have t := present C i
  have t' := upcoming C i
  unfold occurrence at t t'
  have hr := cut_room t.room t'.room
  have hS := cut_large (R := C.R) (S := C.S) (j := j₀) (j' := j₁)
    (t.tends.eventually (C.geometry.large.mono fun _ h => h.2.2))
    (t'.tends.eventually (C.geometry.large.mono fun _ h => h.2.2))
  exact Actual.Stream.collect h i C.W.sites (S := S₀) Sₙ (fun _ _ => C.hh _)
    hd.small hd.kernel hd.respects hv (Actual.Stream.moving hp) (Actual.Stream.moving hb) hr hS ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
