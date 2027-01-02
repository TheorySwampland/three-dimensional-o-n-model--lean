module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Uniform

/-! Move the physical fine test to every child of the same cell. The
uniform moment for removing the cutoff comes from the directional
charge at the preceding time of this very reading. -/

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

theorem fine_actual
    (hJ' : Depth.Common g w J')
    (hu : Exchange.Inputs g (actual w J') v.K v.U.letter (layers Z) U)
    (he : 0 < entry v.system v.W 0 0)
    {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} (hf : Magnet.Correct ν ψ e ξ τ)
    (hs : Exchange.Sensors ν ψ e ξ τ v.interior v.U.letter (layers Z) g (actual w J))
    (hB : F.ends = b.ends) :
    ∀ k K N : ℕ, 1 ≤ K → 1 ≤ N → ∀ᶠ z : ℕ × ℕ in TreeJet.late g (actual w J'),
      FineRow v.K F b (Seed.mark v) U (fun s j => Lag.charge d a.R s j) Y K N k z.1 z.2 := by
  intro k K N hK _
  refine fine_row (sample a d hJ' hu he hf hs k) hB hu.consistent hu.shifted ?_ hK N
  intro i hi
  exact Panel.charge_envelope (R := a.R) d C.axis.speed hJ'
    a.response.growth a.response.zero k i hi (by norm_num : (0:ℝ) < 1/2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
