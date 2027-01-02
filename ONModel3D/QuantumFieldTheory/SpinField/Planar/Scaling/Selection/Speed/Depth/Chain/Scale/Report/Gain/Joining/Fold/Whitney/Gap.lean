module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Coordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The change of the detector base and both trial arguments are small on the same logarithmic window, including the negative layers. -/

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

theorem gap_price {a : ℕ → ℝ} (hw : PositiveScale l w) (ha : PositiveScale l a)
    (h : a =O[l] w) :
    (fun s => a s ^ ((9:ℝ)/10)) =O[l] room w := by
  refine IsBigO.of_bound (Real.exp (9/10)) ?_
  filter_upwards [Lag.Recenter.included hw h,ha.pos] with s hs hp
  rw [Real.norm_of_nonneg hp.le] at hs
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,room,Real.norm_of_nonneg (rate_pos ..).le]
  refine (Real.rpow_le_rpow hp.le hs (by norm_num : (0:ℝ) ≤ 9/10)).trans_eq ?_
  rw [Real.rpow_def_of_pos (show 0 < Lag.Recenter.radius w s from rate_pos ..),rate,Lag.Recenter.window_radius,
    Lag.Recenter.radius,rate,Real.log_exp,← Real.exp_add]
  exact congrArg Real.exp (by ring)

include a in
theorem gap_bound :
    (fun s => gapAt D₀ Z (now i.val s) (thenAt i.val s)) =O[l] room w := by
  have h := linked C
  have hs := scale_le a.bound
  obtain ⟨j,hj⟩ := select_position C.axis.speed h.positive hs i
  obtain ⟨L,hL,hl⟩ := j.size
  have hh := Actual.Residual.detector h (by positivity : 0 < L+1)
    (by norm_num : (9:ℝ)/10 < 1)
  refine (IsBigO.of_norm_eventuallyLE ?_).trans (gap_price C.axis.speed h.positive hs)
  filter_upwards [hl,h.positive.large,hh] with s hl hu hh
  rw [hj] at hl
  exact hh _ (hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans hu)))

include C in
theorem forward_bounded [l.NeBot] :
    BoundedCoeff l L₀ ∧ Tendsto (fun s => Meet.Posterior.first (L₀ s)) l (𝓝 1) :=
  linear C.aligned st.coordinates.experiment

theorem shifted_step [l.NeBot] (ht : Admissible l w τ) (hx : x =O[l] w) (hk : 2*N ≤ k) :
    (fun s => jet (L₀ ∘ layerTime τ i.val) k (jet (track a.R τ i.val) k x) s -
      jet (track a.R τ (fun t => i.val t+1)) k x s) =O[l] fun s => w s^N := by
  have hw := C.axis.speed
  have hu := ht.moved hw a.window.common i
  have hb := bounded_reindex (forward_bounded (C := C)).1 hu
  have hc : Controlled l (Lag.Recenter.radius w) (L₀ ∘ layerTime τ i.val) :=
    fun m => Meet.Green.slow_of_bound (Lag.Recenter.positive hw) (hb m)
  refine (track_comp hw i ht a.response.growth a.response.zero hx hc hk).congr' ?_ EventuallyEq.rfl
  filter_upwards [update a i ht] with s hs
  exact congrArg (jet (L₀ ∘ layerTime τ i.val) k (jet (track a.R τ i.val) k x) s - ·)
    (congrArg (fun f : FormalMultilinearSeries ℝ X₀ X₀ => f.partialSum (k+1) (x s)) hs.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
