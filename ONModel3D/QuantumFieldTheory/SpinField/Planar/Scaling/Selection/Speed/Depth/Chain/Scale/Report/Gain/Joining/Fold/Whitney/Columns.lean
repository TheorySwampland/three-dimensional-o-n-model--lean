module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Base

/-! Evaluate both calibrated word expansions on all subsets of each moving box. Both visits keep the original degree, precision, and choice of response. -/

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
    {C : Calibration hν ε δ M st l w Z hκ r f}
    [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader A} {src : Modes V → Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Family V.K st.coordinates.detector φ sensor src
      (Magnetic.Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Magnetic.Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (a : C.Reading J n Φ hT)

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "d₀" => Selection.Layer.displacement D₀ (layers Z)
local notation "U₀" => C.words J a.R
open Meet (BoundedCoeff jet)
open Meet.Trajectory (Growth Position layer)
open Meet.Posterior (first)
open Meet.Reading (positive project)
open Actual.Test (tests Dual)
open Actual (measured_rows)
open Actual.Window (evaluate)
open Selection.Path.Series (Family)
open Selection.Path (bounded_reindex)

local notation "G₀" => measured_rows (Actual.Jet.row C.R C.F)
local notation "L₀" => transfer (measured_rows (Actual.Jet.row C.R C.F))
  (st.coordinates.detector.pull V.K)
local notation "α" => Actual.size st.coordinates.detector
  (fun s => layers Z (s+1)) (layers Z) w 1

variable {τ : ℕ → ℕ} {k B N : ℕ}
    (i : Position l w)
open Lag.Recenter (room)
open Meet (rate)
open Meet.Green (Controlled rate_pos)
open Selection.Layer (displacement)
open Selection.Path (origin)
open Actual.Residual (unit_power unit_positive absorb_nat)

variable {x : ℕ → Modes V}
local notation "d" => displacement st.coordinates.detector (layers Z)

theorem columns [l.NeBot] (hn : (fun t => w (t+1)) =O[l] w)
    (hu : Local l w hκ C.hz D₀ G₀) : Cylinders l w d U₀ := by
  intro B q M L hL
  have hw := C.axis.speed
  filter_upwards [accurate a hn hu B (M+1+1) hL,hu B q (M+1),
    eventually_ge_atTop (2*(M+1))] with k ha hl hk
  refine select_layer hw B ?_
  intro i hi
  let Y := fun s => Meet.depth w B s^q
  suffices ∀ᶠ s in l, ∀ p : Actual.Reverse.Test A (Y s), (∀ z, |p z| ≤ 1) →
      ∀ x, ‖x‖ ≤ L*w s →
      |total U₀ k s (i.val s) p (d s+x) - total U₀ k (s+1) (i.val s) p x| ≤ w s^M by
    filter_upwards [this] with s hs S hS f hf y hy
    change |total U₀ k s (i.val s) f (d s+y) - total U₀ k (s+1) (i.val s) f y| ≤ w s^M
    rw [total_box (C.base J) a.R _ _ _ hS,total_box (C.base J) a.R _ (s+1) _ hS]
    exact hs _ (fun z => hf _) y hy
  refine select_test (r := Y) ?_
  intro p hp
  refine select_ball (hw.pos.mono fun _ hs => mul_pos hL hs) ?_
  intro x hx
  refine observe a i hn hp (ball_bound hw hx) hk ?_ ?_
  · filter_upwards [ha,hi,hx] with s ha hi hx
    exact ha _ hi _ hx
  filter_upwards [hl,hi,hp] with s hl hi hp z hz
  exact hl _ hi _ hz _ le_rfl _ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
