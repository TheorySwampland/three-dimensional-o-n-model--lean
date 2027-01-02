module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Mark

/-! Take both one-step comparisons from a single calibrated reading. The ordinary comparison needs no row norm, while the insertion uses the real two-point bounds on the sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Critical Reference NonGaussian Filter Asymptotics
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Actual Network Recovery.Letter
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Weight (actual)
open scoped Classical Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)] [BorelSpace (A × Tag.Bits)]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {v : Model Q Δ m (A × Tag.Bits)} {ν : Collision.State}
    {β : ℝ} {hβ : 0 < β}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {z : Stationary v}
    {g l : Filter ℕ} [g.NeBot] {w J J' : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)}
    {f : ℕ → Update.Layers (A × Tag.Bits)}
    {C : Bridge.Calibration hν ε δ M z g w Z hβ r f}
    [FiniteDimensional ℝ (Modes v)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes v → H} {sensor : Modes v → Reader (A × Tag.Bits)} {src : Modes v → Reference.Source}
    {c₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {Y₀ : (Fin z.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    {n : ℕ} {Φ : Reference.Family v.K z.coordinates.detector φ sensor src
      (Trace.table z.setup.orthonormalBasis.toBasis c₀ Y₀)}
    {hT : Trace.TableData z.coordinates.drift (MvPowerSeries.subst z.coordinates.inverse ∘
      Letter.Center.Test.words v.estimates z.setup.dynamics.Q) c₀ Y₀}
    (a : C.Reading J n Φ hT)
    (d : Potential.Directions (Potential.Exact.profile C) z.setup.orthonormalBasis)
    {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r₀ : ℕ} {o : F.Tables} {Y : Flow.Family → ℝ}
    (B : F.Solvable ι N r₀ o Y)

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

local notation "U" => C.words J a.R
local notation "V" => Meet.Posterior.Base.drift (C.base J)
  (Meet.Detection.Cylinders.operator (Meet.Reading.Tests.cylinders (Test.tests (A × Tag.Bits)))
    z.coordinates.detector) a.R
local notation "K₀" => Lag.column z.setup.orthonormalBasis.toBasis B
  (inserted d a.R U (Seed.mark v))

theorem turn (hl : l ≤ g) (hJ' : Depth.Common l w J')
    (hN : ∀ᶠ s in l, actual w J' s ≤ actual w J s)
    (hn : (fun s => w (s+1)) =O[l] w)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Selection.Path.Series.Family ℕ (Modes v) E) (k h L b : ℕ) :
    OnWindow l w k h L b (Ordinary.moved (lagCut w J' (Ordinary.action a.R P)) V h) :=
  Align.action_window C.aligned C.axis.speed a.window.common a.exact a.response
    z.coordinates.experiment hl hJ' hN hn P k h L b

theorem shifted (hl : l ≤ g) (hJ' : Depth.Common l w J')
    (hN : ∀ᶠ s in l, actual w J' s ≤ actual w J s)
    (hn : (fun s => w (s+1)) =O[l] w) (hv : Meet.BoundedCoeff l V)
    (hK : RefinedField l w J' K₀)
    (he : 0 < entry v.system v.W 0 0)
    {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} (hf : Magnet.Correct ν ψ e ξ τ)
    (hs : Exchange.Sensors ν ψ e ξ τ v.interior v.U.letter (layers Z) g (actual w J))
    (h L b : ℕ) :
    OnWindow l w F.long h L b (shiftError (lagCut w J' (rawColumn w J' K₀)) V h) := by
  have hr := sensor_floors hν hf (inv_pos.mpr he) C.axis.speed a.window.common hs
  exact shift (p := Potential.Exact.profile C) d _ Tag.mark
    a.exact a.response C.aligned z.coordinates.experiment C.axis.speed a.window.common
    B hl hJ' hN hn hv hK a.window.spatial a.window.temporal
    (fun _ _ => (Tag.abs_mark ..).le) hr h L b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
