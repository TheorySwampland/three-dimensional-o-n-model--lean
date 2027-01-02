module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Select

/-! Retrieve the uniform local comparison from the linked trials. The lower bound on the order is independent of the moving time, the site set, and the vector. -/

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

open Actual (measured_rows)
open Actual.Window (evaluate)
open Selection.Layer (displacement)

local notation "G₀" => measured_rows (Actual.Jet.row C.R C.F)

variable [FiniteDimensional ℝ (Modes V)] [l.NeBot]

theorem local_readings (hd : displacement D₀ (layers Z) =O[l] w)
    (h : ∀ i : Position l α, ∀ n : ℕ, 12 ≤ n → ∀ x : ℕ → X₀,
      (∀ᶠ s in l, ‖x s‖ ≤ y₀ s^8) →
      (∀ᶠ s in l, ‖addGap D₀ Z i.val x s‖ ≤ y₀ s^8) → Joined C i n x) :
    Local l w hκ C.hz D₀ G₀ := by
  intro B u N
  have hα := scale_le hd
  filter_upwards [eventually_ge_atTop (2*effort N+12)] with k hk
  refine Actual.Ancestor.Coordinate.Field.select C.axis.speed B ?_
  intro j
  obtain ⟨i,hi⟩ := select_position C.axis.speed (linked C).positive hα j
  rw [← hi]
  refine select_ball (radius_pos C.axis.speed) ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := allowance C i hx
  have hp := pair C i k x (h i k (by omega) x h₁ h₂) hα B u N hk
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
