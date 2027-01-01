module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Window

/-! The actual reading has the required first derivative at every fixed lag and the correct unperturbed law at all offsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Filter Reference MeasureTheory NonGaussian Critical
open Chain.Scale.Report.Gain.Carrier.Contact (Words model_positive)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Actual
open scoped Classical Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {v : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {z : Stationary v}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {C : Bridge.Calibration hν ε δ M z g w Z hκ r f}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

local notation "D" => z.coordinates.detector
local notation "B" => z.setup.orthonormalBasis
local notation "X" => Modes v
local notation "p₀" => MvPowerSeries.subst z.coordinates.inverse ∘
  Letter.Center.Test.words v.estimates z.setup.dynamics.Q

variable [FiniteDimensional ℝ (Modes v)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes v → H} {sensor : Modes v → Reader A} {src : Modes v → Reference.Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin z.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Reference.Family v.K z.coordinates.detector φ sensor src
      (Trace.table z.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Trace.TableData z.coordinates.drift (MvPowerSeries.subst z.coordinates.inverse ∘
      Letter.Center.Test.words v.estimates z.setup.dynamics.Q) c Y₀}
    (a : C.Reading J n Φ hT)

local notation "U" => C.words J a.R

theorem law (s : ℕ) (i : ℤ) (T : Finset Site) (x : ↥T → A) :
    Selection.Path.origin (U i T x s) = entries (Z (move i s)) T x :=
  Survey.at_word a.approach a.response s i T x

theorem tangent [g.NeBot] (j : ℤ) (y : X) :
    Tendsto (fun s => Window.direction a.R (fun _ => j) s 1 (fun _ => y)) g (𝓝 y) := by
  have e : Letter.Experiment v.K (B).toBasis D p₀ (Φ.letter 0) := by
    rw [a.letter]
    exact z.coordinates.experiment
  exact returning C.aligned e a.returns a.approach a.response
    (Layer.Word.depth_top C.axis.speed a.window.common.nonneg a.window.common.room
      (.of_forall fun _ => le_rfl)) j y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
