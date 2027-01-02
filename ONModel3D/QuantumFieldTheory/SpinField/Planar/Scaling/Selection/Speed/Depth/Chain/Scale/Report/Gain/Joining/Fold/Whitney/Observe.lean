module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Curved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Balance

/-! Compare a single moving real test by inserting the two local full laws. The detector mismatch and both composition errors are all paid before taking the orderwise limit. -/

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

local notation "later" => (fun s : ℕ => s+1)

theorem observe (hn : (fun t => w (t+1)) =O[l] w)
    (hp : ∀ᶠ s in l, ∀ y, |p s y| ≤ 1) (hx : x =O[l] w)
    (hk : 2*(N+1) ≤ k)
    (he : ∀ᶠ s in l, ‖discrepancy D₀ Z a.R k s (i.val s) (x s)‖ ≤ w s^(N+1+1))
    (hr : ∀ᶠ s in l, ∀ z, ‖z‖ ≤ radius w s →
      |evaluate (Y s) (p s) (localRow hκ C.hz G₀ (now i.val s) k
        (gapAt D₀ Z (now i.val s) (thenAt i.val s)+z)) -
      evaluate (Y s) (p s) (localRow hκ C.hz G₀ (thenAt i.val s) k z)| ≤ w s^(N+1)) :
    ∀ᶠ s in l, |total U₀ k s (i.val s) (p s) (d s+x s) -
      total U₀ k (s+1) (i.val s) (p s) (x s)| ≤ w s^N := by
  have hw := C.axis.speed
  have hJ := a.window.common
  have h₀ := initial l w
  have h₁ := successor hw hJ hn
  let X := fun s => d s+x s
  let y := jet (track a.R id i.val) k X
  let y' := jet (track a.R later i.val) k x
  let z := fun s => gapAt D₀ Z (now i.val s) (thenAt i.val s)+y' s
  let T (j : ℕ → ℕ) (y : ℕ → X₀) (s : ℕ) :=
    evaluate (Y s) (p s) (localRow hκ C.hz G₀ (j s) k (y s))
  have hX : X =O[l] w := a.bound.add hx
  have hy : y =O[l] room w := track_bound hw i h₀ a.response.growth a.response.zero hX k
  have hy' : y' =O[l] room w := track_bound hw i h₁ a.response.growth a.response.zero hx k
  have hz : z =O[l] room w := (gap_bound a i).add hy'
  have ha := curved a i h₀ hp hX hk
  have hb := curved a i h₁ hp hx hk
  have hc := change_test (C := C) i hJ h₀ hp hy hz (N := N+1) he k
  have hd : (fun s => T (now i.val) z s - T (thenAt i.val) y' s) =O[l] fun s => w s^(N+1) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [room_fits hw hy',hr] with s hs hr
    rw [Real.norm_eq_abs]
    exact hr _ hs
  refine Actual.Window.consume hw ?_
  refine (((ha.neg_left.add hc).add hd).add hb).congr_left fun s => ?_
  change -(T (now i.val) y s - total U₀ k s (i.val s) (p s) (X s)) +
      (T (now i.val) y s - T (now i.val) z s) +
      (T (now i.val) z s - T (thenAt i.val) y' s) +
      (T (thenAt i.val) y' s - total U₀ k (s+1) (i.val s) (p s) (x s)) = _
  rw [neg_sub,sub_add_sub_cancel,sub_add_sub_cancel,sub_add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
