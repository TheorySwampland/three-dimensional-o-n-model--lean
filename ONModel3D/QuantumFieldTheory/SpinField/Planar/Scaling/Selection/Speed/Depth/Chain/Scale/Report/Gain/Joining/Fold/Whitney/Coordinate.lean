module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Transition

/-! Use the exact posterior and forward identities together on both sides of the time shift. Each identifies an actual row at the moving physical index. -/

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

theorem update (hτ : Admissible l w τ) :
    ∀ᶠ s in l, let t := layerTime τ i.val s
      let T := argument a.R (τ s) (i.val s)
      Kernel.functional (layer (a.R (τ s))) (i.val s) = (G₀ t).terms.comp T ∧
      (L₀ t).comp T = argument a.R (τ s) (i.val s+1) := by
  have hw := C.axis.speed
  have hJ := a.window.common
  have hr := (Contact.room hw hJ.nonneg hJ.room).interior
  refine hτ.pull hw i (P := fun t j =>
    Kernel.functional (layer (a.R t)) j = (G₀ (move j t)).terms.comp (argument a.R t j) ∧
    (L₀ (move j t)).comp (argument a.R t j) = argument a.R t (j+1)) ?_
  intro j
  filter_upwards [Actual.Integrability.edge a.exact a.response j,
    Actual.Ancestor.Coordinate.Forward.transition a.exact a.response,
    Meet.Trajectory.Large.inside hr hw j,Meet.Trajectory.Large.inside hr hw (j.next hw)]
    with s he ht hj hj'
  have h₁ := he hj hj'
  have h₂ := ht _ hj hj'
  rw [Actual.Row.rows,Actual.Row.index,ite_eq_left hj] at h₁ h₂
  exact ⟨h₁,h₂⟩

include a in
theorem pair_push :
    ∀ᶠ s in l,
      V.K.push (layers Z s (i.val s)) = layers Z s (i.val s+1) ∧
      V.K.push (layers Z (s+1) (i.val s)) = layers Z (s+1) (i.val s+1) := by
  have h := linked C
  obtain ⟨j,hj⟩ := select_position C.axis.speed h.positive (scale_le a.bound) i
  filter_upwards [h.updates j] with s hs
  rw [hj] at hs
  exact hs.symm

theorem row_start (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ s in l, ∀ y : X₀, (argument a.R s 0).partialSum (k+1) y = y := by
  filter_upwards [Lag.Align.central C.aligned C.axis.speed a.window.common a.exact a.response k]
    with s hs y
  have he (x : X₀) : (argument a.R s 0).partialSum (k+1) x =
      (FormalMultilinearSeries.id ℝ X₀ 0).partialSum (k+1) x := by
    rw [FormalMultilinearSeries.partialSum,FormalMultilinearSeries.partialSum]
    exact Finset.sum_congr rfl fun m hm =>
      congrArg (fun f => f (fun _ => x)) (hs m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
  rw [he,Selection.Path.Move.id_jet _ hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
