module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Certificate

/-! Use the same measured density for the signed field test and for the uncut table at every admissible width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks Drawing)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent Converges sample)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (Guard response project views CylinderBound bounded_project)
variable {m : Mesh ν S p Q 1} {Y : Field 2 → ℝ} {μ : FieldLaw 2}
    {T : Table} {v : Field 2 → ℝ} {U : Set (Point 2)} {M N : ℝ}

open Acceleration.Support (Fiber)
open Mobius.Table (diagram Sound)
variable {u r : ℝ} {V : Finset Site} {Φ : Flow.Frame κ} {w : Fiber Φ u r V}


open Zoom (signedMass bareCost Watches Signed raw)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open Frontier.Letter.Pairing (complexity)
open UniqueCFT.Report (Law)
variable {α c : ℝ} {I : Finset Site} {Z : Type} [Fintype Z]
    {P : Reference.Sensor (Field 2) Z} {f : (↥I → Z) → ℝ}

attribute [local instance 2000] Frontier.Letter.Physical.indexDecidable
  Frontier.Letter.Physical.stopDecidable

open Equator.Rigid (Growth)
open Network.Eliminate (low)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {l d : ℝ}
    [FiniteDimensional ℝ (low Q Δ l)] {η : Flow.Wide}
    {X : Calibration.High.Supply κ Q Δ l d u η}


variable {ℓ : ℕ} {w₀ : Flow.Family}

theorem Measures.square (h : Measures hν m X D H q O ℓ w₀ v) :
    MemLp v 2 (normalizedLaw Q).toMeasure :=
  MeasuredAt.memLp h

theorem Measures.integrable (h : Measures hν m X D H q O ℓ w₀ v) :
    Integrable v (normalizedLaw Q).toMeasure :=
  h.square.integrable one_le_two

theorem Measures.total (h : Measures hν m X D H q O ℓ w₀ v)
    (hw : Flow.Legal X.F.protect X.F.ratio.val w₀.2) (θ : Flow.Wide) :
    X.m.a ^ Flow.count w₀.2 * (∫ ω, v ω ∂(normalizedLaw Q).toMeasure) =
      Flow.value X.F.cost X.F.period_pos X.o θ.width w₀ := by
  have he := h.2.2.2.1
  rw [he,X.stable θ,Calibration.High.weight,Flow.reference_eq hw]
  exact congrArg (X.m.a ^ Flow.count w₀.2 * ·)
    (Flow.plot_scale X.valid.sound (stretch X.F ℓ) (w := w₀) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
