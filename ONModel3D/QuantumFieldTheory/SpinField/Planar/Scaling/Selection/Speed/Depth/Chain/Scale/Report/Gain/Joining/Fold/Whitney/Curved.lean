module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Perturb

/-! For a moving box and its normalized test, identify the actual word polynomial with the polynomial local law after evaluation of the detector coordinate. -/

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

open Actual.Window (functional)
open Actual.Reverse (Test)
open scoped Classical
variable {u : ℕ} {p : ∀ s, Test A (Meet.depth w B s^u)}

local notation "Y" => (fun s => Meet.depth w B s^u)
local notation "H₀" => functional G₀ (layerTime τ i.val) Y p

include C in
theorem tested_control {b : ℕ → ℝ} (hw : PositiveScale l b)
    (ht : window w =O[l] window b)
    (hJ : Depth.Common l w J) (hτ : Admissible l w τ)
    (hp : ∀ᶠ s in l, ∀ y, |p s y| ≤ 1) :
    Controlled l b H₀ := by
  have hG := Actual.Window.prices (Actual.directions X₀) C.aligned.priced
  exact Actual.Window.controlled hw hG (hτ.moved C.axis.speed hJ i)
    (log_price C.axis.speed hw ht B u) hp

theorem curved (hτ : Admissible l w τ)
    (hp : ∀ᶠ s in l, ∀ y, |p s y| ≤ 1) (hx : x =O[l] w) (hk : 2*N ≤ k) :
    (fun s =>
      evaluate (Y s) (p s) (localRow hκ C.hz G₀ (layerTime τ i.val s) k
        (jet (track a.R τ i.val) k x s)) -
      total U₀ k (τ s) (i.val s) (p s) (x s)) =O[l] fun s => w s^N := by
  have hw := C.axis.speed
  have hQ := tested_control (C := C) i (Lag.Recenter.positive hw) (half_window hw)
    a.window.common hτ hp
  refine (track_comp hw i hτ a.response.growth a.response.zero hx hQ hk).congr' ?_
    EventuallyEq.rfl
  filter_upwards [update a i hτ] with s he
  have hr := total_row (C.base J) a.R G₀ k (τ s) (i.val s) (p s) (x s) he.1
  erw [hr,localRow,map_add]
  have h₁ : (C.base J).law (τ s) (i.val s) =
      (Actual.Test.sample (Z (layerTime τ i.val s)) (positive (C.hz _) hκ)).law := rfl
  rw [h₁,add_sub_add_left_eq_sub]
  exact congrArg (· - _) (Meet.Green.observe_jet (fun r => evaluate (Y r) (p r))
    (fun r => (G₀ (layerTime τ i.val r)).terms) k (jet (track a.R τ i.val) k x) s)

include C in
theorem change_test (hJ : Depth.Common l w J) (hτ : Admissible l w τ)
    (hp : ∀ᶠ s in l, ∀ y, |p s y| ≤ 1) {y z : ℕ → X₀}
    (hy : y =O[l] room w) (hz : z =O[l] room w)
    (he : ∀ᶠ s in l, ‖y s-z s‖ ≤ w s^(N+1)) (k : ℕ) :
    (fun s => evaluate (Y s) (p s) (localRow hκ C.hz G₀ (layerTime τ i.val s) k (y s)) -
      evaluate (Y s) (p s) (localRow hκ C.hz G₀ (layerTime τ i.val s) k (z s))) =O[l]
        fun s => w s^N := by
  have hw := C.axis.speed
  have hQ := tested_control (C := C) i hw (isBigO_refl _ _) hJ hτ hp
  have ht := (Lag.Recenter.room_positive hw).zero
  refine (perturb hw hQ (hy.trans_tendsto ht) (hz.trans_tendsto ht) he k).congr_left fun s => ?_
  rw [localRow,localRow,map_add,map_add,add_sub_add_left_eq_sub]
  exact congrArg₂ (· - ·)
    (Meet.Green.observe_jet (fun r => evaluate (Y r) (p r))
      (fun r => (G₀ (layerTime τ i.val r)).terms) k y s)
    (Meet.Green.observe_jet (fun r => evaluate (Y r) (p r))
      (fun r => (G₀ (layerTime τ i.val r)).terms) k z s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
