module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Uniform
import Mathlib.Tactic.Positivity

/-! Move one complete detector step on both visits. The two composition errors are evaluated at the same order as the local comparison, before the layer and vector are selected. -/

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

def discrepancy {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [Nonempty A] [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Detector A X) (Z : ℕ → Letters A)
    (R : Family ℕ X (Meet.Resolvent.Sequence (X × Dual A)))
    (k s : ℕ) (i : ℤ) (x : X) :=
  (argument R s i).partialSum (k+1) (displacement D (layers Z) s + x) -
    (gapAt D Z (move i s) (move i (s+1)) + (argument R (s+1) i).partialSum (k+1) x)

theorem consume_norm {Y : Type*} [NormedAddCommGroup Y] {z : ℕ → Y}
    (hw : PositiveScale l w) (h : z =O[l] fun s => w s^(N+1)) :
    ∀ᶠ s in l, ‖z s‖ ≤ w s^N := by
  simpa only [abs_of_nonneg (norm_nonneg _)] using Actual.Window.consume hw h.norm_left

theorem ball_bound {Y : Type*} [NormedAddCommGroup Y] {z : ℕ → Y} {L : ℝ}
    (hw : PositiveScale l w) (hz : ∀ᶠ s in l, ‖z s‖ ≤ L*w s) : z =O[l] w := by
  refine IsBigO.of_bound L ?_
  filter_upwards [hz,hw.pos] with s h hp
  rwa [Real.norm_of_nonneg hp.le]

local notation "err" => discrepancy st.coordinates.detector Z a.R

theorem start_error (hk : 1 ≤ k) :
    ∀ᶠ s in l, ∀ x : X₀, err k s 0 x = 0 := by
  have hh := row_start a k hk
  filter_upwards [hh,(Contact.shifted C.axis.speed a.window.common le_rfl).eventually hh] with s h h' x
  rw [discrepancy,h,h',← gap_zero]
  simp only [gapAt,Chain.Scale.Report.gap,layers,sub_self]

theorem balance [l.NeBot] (hn : (fun t => w (t+1)) =O[l] w)
    (hu : Local l w hκ C.hz D₀ G₀) (B N : ℕ) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window w s →
      ∀ x, ‖x‖ ≤ L*w s →
      ‖err k s (i+1) x‖ ≤ 2*‖err k s i x‖ + w s^N ∧
      ‖err k s i x‖ ≤ 2*‖err k s (i+1) x‖ + w s^N := by
  have hw := C.axis.speed
  have hJ := a.window.common
  have h₀ := initial l w
  have h₁ := successor hw hJ hn
  obtain ⟨hb,hl⟩ := forward_bounded (C := C)
  filter_upwards [hu.forward hw V.K B (N+1),eventually_ge_atTop (2*(N+1+1))] with k hf hk
  refine select_layer hw B ?_
  intro i hi
  refine select_ball (hw.pos.mono fun _ hp => mul_pos hL hp) ?_
  intro x hx
  have hx := ball_bound hw hx
  let X := fun s => d s + x s
  let u := jet (track a.R id i.val) k X
  let v := jet (track a.R (fun s => s+1) i.val) k x
  let g := fun s => gapAt D₀ Z (now i.val s) (thenAt i.val s)
  let z := fun s => g s + v s
  have hX : X =O[l] w := a.bound.add hx
  have hU : u =O[l] room w := track_bound hw i h₀ a.response.growth a.response.zero hX k
  have hV : v =O[l] room w := track_bound hw i h₁ a.response.growth a.response.zero hx k
  have hZ : z =O[l] room w := (gap_bound a i).add hV
  have ht := h₀.moved hw hJ i
  have he := from_identity hw (bounded_reindex hb ht) (hl.comp ht) hU hZ
    (show 1 ≤ k by omega)
  have hu₀ := shifted_step a i h₀ hX hk
  have hu₁ := shifted_step a i h₁ hx hk
  filter_upwards [consume_norm hw hu₀,consume_norm hw hu₁,hi,
    he,hf,pair_push a i,room_fits hw hV,absorb_nat hw (Nat.lt_succ_self N) 6]
    with s hs hs' hi he hf hp hv hr
  have hc := hf _ hi _ hv hp.1 hp.2
  have hh := two_sided (u := u s) (v := v s) (g := g s) hs hs' hc he
  exact ⟨hh.1.trans (add_le_add le_rfl hr),hh.2.trans (add_le_add le_rfl hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
