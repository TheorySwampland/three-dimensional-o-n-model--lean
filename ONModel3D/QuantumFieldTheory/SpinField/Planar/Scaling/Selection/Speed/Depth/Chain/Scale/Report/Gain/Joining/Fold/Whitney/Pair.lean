module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Testing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.BoxPrice

/-! Pass from one linked pair to the actual pair of polynomial laws. The requested accuracy is chosen before the moving layer and the argument. -/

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

open Finset
open Actual.Overlap (Trial)
open Actual.Overlap.Neighbor (reset)
open Actual.Placement (field)
open Actual.Reverse (center lift)
local notation "π₀" => (fun s => min_le_left (C.S (now i.val s)) (C.S (thenAt i.val s)))
local notation "π₁" => (fun s => min_le_right (C.S (now i.val s)) (C.S (thenAt i.val s)))
local notation "h₀" => (fun s t => C.hz (C.a s+(t+1)))

variable (n : ℕ) (x : ℕ → Modes V)

open Actual.Window (evaluate)
open Actual (measured_rows)
open Actual.Whitney (Linked)
open Actual.Residual (unit_positive)
local notation "x₀" => addGap D₀ Z i.val x
local notation "G₀" => measured_rows (Actual.Jet.row C.R C.F)

def Joined : Prop :=
  ∃ V' G, Linked V.interior V.U.letter hκ l y₀ (p := P₁) (q := Q₁)
    (fun _ => C.hz _) (fun _ => C.hz _) (fun _ => C.hh _)
    S₀ D₀ C.W.sites Sₙ V' (earlierField C i n x) G
      (earlierRow C i n x) (laterRow C i n x) n

variable [FiniteDimensional ℝ (Modes V)] [l.NeBot]

theorem pair (h : Joined C i n x)
    (hα : α =O[l] w) (B u N : ℕ) (hn : 2*effort N+12 ≤ n) :
    ∀ᶠ s in l, ∀ R ≤ Meet.depth w B s ^ u, ∀ f : Actual.Reverse.Test A R,
      (∀ z, |f z| ≤ 1) →
      |evaluate R f (localRow hκ C.hz G₀ (j₀ s) n (x₀ s)) -
        evaluate R f (localRow hκ C.hz G₀ (j₁ s) n (x s))| ≤ w s^N := by
  let : CompleteSpace (Modes V) := FiniteDimensional.completeSpace ℝ _
  have ht := (linked C).positive
  have hy := unit_positive ht
  have hn' : 0 < n := by omega
  obtain ⟨V',G,h⟩ := h
  obtain ⟨d,hd⟩ := tested C.W (both_route C i) (linked C).floor C.omitted C.positive hy h
    (central C i n x hn') (effort_large N) hn
  have hS := fits C.axis.speed hy (relative C.axis.speed ht hα) (both_wide C i) B u
  have hW := box_price C.axis.speed ht hα N B u d
  have h₁ := evaluate_trial C.series (present C i) π₀ Sₙ x₀ hn' C.hz
  have h₂ := evaluate_trial C.series (upcoming C i) π₁ Sₙ x hn' C.hz
  filter_upwards [hd,hS,hW,h₁,h₂] with s hd hS hW he he' R hR f hf
  have hr := hR.trans hS
  rw [he _ hr f,he' _ hr f]
  have hh := (hd R hr f hf).trans (hW R hR)
  simp only [view,Actual.Residual.atOffset,add_zero] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
