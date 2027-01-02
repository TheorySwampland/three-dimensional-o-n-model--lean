module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs

/-! Use the physical lower law and the very same measured Taylor rows to initialize both arms. This also supplies the common reference floors and the moment of the untruncated charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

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
    {g l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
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
    {κ : Type} [Fintype κ] {F : Flow.Frame κ} {b : Network.Flow.Mark.Book κ}

set_option maxHeartbeats 2600000
set_option maxRecDepth 6144
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

local notation "U" => C.words J a.R
local notation "Y" => Axis.field F b (inserted d a.R U (Seed.mark v))

theorem sample
    (hJ' : Depth.Common g w J')
    (hu : Exchange.Inputs g (actual w J') v.K v.U.letter (layers Z) U)
    (he : 0 < entry v.system v.W 0 0)
    {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} (hf : Magnet.Correct ν ψ e ξ τ)
    (hs : Exchange.Sensors ν ψ e ξ τ v.interior v.U.letter (layers Z) g (actual w J)) (k : ℕ) :
    Base.Sample g (actual w J') v.K (Seed.mark v) U (fun t => Z (Panel.previous t))
      (fun s j => Lag.charge d a.R s j) k := by
  refine ⟨hu.production,hu.baseline,?_,fun t => C.hh (Panel.previous t),?_,?_⟩
  · intro t S p
    exact Survey.at_word a.approach a.response _ _ _ _
  · obtain ⟨d₀,M,hM,ht⟩ := Panel.sensor_floors hν hf (inv_pos.mpr he)
      C.axis.speed a.window.common hs
    exact ⟨d₀,M,hM,(Panel.lower_time C.axis.speed hJ').eventually ht⟩
  intro ε hε
  filter_upwards [Panel.charge_envelope (R := a.R) d C.axis.speed hJ'
    a.response.growth a.response.zero k 2 le_rfl hε] with t ht x hx y hy
  exact (ht x hx y hy).mono le_rfl (by norm_num) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
