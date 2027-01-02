module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.ReadingPrice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Iterate
import Mathlib.Tactic.Linarith

/-! Iterate from the pinned detector at relative time zero in either direction. Only the original logarithmic window enters the final geometric cost. -/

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

theorem signed_bound {E : Type} [NormedAddCommGroup E] {u : ℤ → E} {r : ℝ}
    (hr : 0 ≤ r) (h₀ : u 0 = 0) (i : ℤ)
    (h : ∀ j : ℤ, j.natAbs ≤ i.natAbs →
      ‖u (j+1)‖ ≤ 2*‖u j‖ + r ∧ ‖u j‖ ≤ 2*‖u (j+1)‖ + r) :
    ‖u i‖ ≤ (2:ℝ)^i.natAbs * r := by
  by_cases hi : 0 ≤ i
  · have he := Lag.Recenter.geometric (e := fun j => u j) hr
      (by simpa using h₀) i.natAbs (fun j hj => by
        simpa only [Nat.cast_succ] using (h j (by omega)).1)
    simpa only [show (i.natAbs:ℤ) = i by omega] using he
  have he := Lag.Recenter.geometric (e := fun j => u (-(j:ℤ))) hr
    (by simpa using h₀) i.natAbs (fun j hj => by
      have hx := (h (-((j+1:ℕ):ℤ)) (by omega)).2
      rwa [show -((j+1:ℕ):ℤ) + 1 = -(j:ℤ) by omega] at hx)
  simpa only [show -(i.natAbs:ℤ) = i by omega] using he

local notation "err" => discrepancy st.coordinates.detector Z a.R

theorem accurate [l.NeBot] (hn : (fun t => w (t+1)) =O[l] w)
    (hu : Local l w hκ C.hz D₀ G₀) (B M : ℕ) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window w s →
      ∀ x, ‖x‖ ≤ L*w s → ‖err k s i x‖ ≤ w s^M := by
  have hw := C.axis.speed
  obtain ⟨N,hN⟩ := absorb hw 1 B M
  filter_upwards [balance a hn hu B N hL,eventually_ge_atTop 1] with k hk hk'
  filter_upwards [hk,hN,start_error a hk',hw.pos] with s hs he h₀ hp i hi x hx
  have hv := signed_bound (u := fun j => err k s j x) (pow_nonneg hp.le N) (h₀ x) i
    (fun j hj => hs j ((Nat.cast_le.mpr hj).trans hi) x hx)
  have h₂ : (2:ℝ)^i.natAbs ≤ Real.exp (i.natAbs:ℝ) := by
    simpa only [← Real.exp_natCast_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith only [Real.add_one_le_exp 1] : (2:ℝ) ≤ Real.exp 1) i.natAbs
  exact hv.trans ((mul_le_mul_of_nonneg_right h₂ (pow_nonneg hp.le N)).trans
    (he _ (by rwa [one_mul])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
