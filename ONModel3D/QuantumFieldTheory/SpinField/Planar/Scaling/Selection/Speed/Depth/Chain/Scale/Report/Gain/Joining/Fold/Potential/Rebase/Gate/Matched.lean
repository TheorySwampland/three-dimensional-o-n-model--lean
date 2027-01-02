module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Gate.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column.Result

/-! Supply both the ordinary and marked comparison from the same physical calibration at the original visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Gate

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Selection.Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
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
open Actual.Residual (view unitScale unit_positive)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (now thenAt smaller earlierField laterField earlierRow laterRow addGap linked
  present upcoming both_settings both_route mount central iteration)
open Actual.Stream (difference)
open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)
open Actual.Update (Layers)

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "P" => (fun s => layers Z (s+1))
local notation "Q₀" => layers Z
local notation "α" => Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1
local notation "y₀" => unitScale (Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1)

local notation "j₀" => now (Subtype.val (origin C))
local notation "j₁" => thenAt (Subtype.val (origin C))
local notation "S₀" => smaller C.S (now (Subtype.val (origin C))) (thenAt (Subtype.val (origin C)))
local notation "P₁" => view (Subtype.val (origin C)) (fun s => layers Z (s+1))
local notation "Q₁" => view (Subtype.val (origin C)) (layers Z)
local notation "Sₙ" => (fun s => le_min (C.geometry.floor (now (Subtype.val (origin C)) s))
  (C.geometry.floor (thenAt (Subtype.val (origin C)) s)))

open Finset

open Actual.Overlap.Neighbor (reset)
open Actual.Whitney (Linked Marked layer)
open Actual.Stream (Match)
open Actual.Reverse (Row)
open Exact (Local Paired)
open Chain.Scale.Report.Gain.Carrier (Decays)
local notation "A₀" => view (Subtype.val (origin C)) (difference V.U.letter P Q₀
  (fun s => spreadLayers f (s+1)) (spreadLayers f))
local notation "hz₀" => (fun s => (C.hz _ : Lower (Q₁ s) κ))
local notation "hz₁" => (fun s => (C.hz _ : Lower (P₁ s) κ))
local notation "hh₀" => (fun s => (C.hh _ : Homogeneous (Q₁ s)))
local notation "hh₁" => (fun s => (C.hh _ : Homogeneous (P₁ s)))
local notation "p₀" => Exact.profile C
variable {n k : ℕ} {x : ℕ → Modes V} {ξ : Modes V}
local notation "x₀" => addGap D₀ Z (Subtype.val (origin C)) x
local notation "G₀" => Actual.Whitney.Dual.moved hκ hz₀ P₁ S₀ (laterRow C (origin C) n x)

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (input)
open Actual.Overlap.Neighbor (reset reset_small)
open Actual.Residual (slice)

variable [FiniteDimensional ℝ (Modes V)] [l.NeBot]
    {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ (Modes V)}
    (d : Directions (Exact.profile C) B)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

omit [l.NeBot] in
theorem matched (n L : ℕ) (hn : 2*(L+11)+12 ≤ n) : Matched C n L := by
  let : CompleteSpace (Modes V) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨u,v⟩ := both_settings C (origin C)
  have h := input C (schedule 0) (origin C)
  have hr := Actual.Overlap.uniform hν C.traced
  have hδ := C.traced.separation hν
  constructor
  · intro x hx hy
    obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := mount C (origin C) n x hx hy (by omega)
    exact Actual.Whitney.linked hν hδ h u v hr h₁ h₂ (by omega)
  intro a ha b hb
  exact Actual.Whitney.marked hν hδ h v hr hb (n+1) a (L+11) ha (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Gate
end
