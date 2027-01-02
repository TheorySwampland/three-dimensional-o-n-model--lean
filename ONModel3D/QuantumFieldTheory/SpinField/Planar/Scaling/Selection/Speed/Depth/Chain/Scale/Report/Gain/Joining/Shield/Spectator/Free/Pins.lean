module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Signed

/-! Choose a charged response to grouped pins. At every subset retain its measured density in physical coordinates. -/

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

variable (h : Certificate hν m X D H q c)

open Translation.Reversal.Monomial (Responses SignedPins unassigned)

include h in
theorem Certificate.pins [Nonempty Z] {I : Finset Site} (O : Finset ↥I → Set (Point 2))
    (ho : ∀ J, Watches P (unassigned I J) (O J)) (ℓ : ℕ) (u₀ : ℝ) (V : Finset Site) :
    ∃ f : Responses X.F u₀ (Flow.Slot.scale X.F ℓ).val V I Z,
      SignedPins P (normalizedLaw Q) c f ∧
      ∀ J w, (∑ i, f J w i) = Flow.value X.F.cost X.F.period_pos X.o η.width w.val ∧
        ∃ v, Measures hν m X D H q (O J) ℓ w.val v ∧ ∀ i,
          f J w i = X.m.a ^ Flow.count w.val.2 *
            signedMass P (normalizedLaw Q) (unassigned I J) v i := by
  choose f hf hh hl he hv using fun J => h.measure (ho J) ℓ u₀ V
  exact ⟨f,⟨hf,hh,hl,he ∅⟩,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
