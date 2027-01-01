module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Quoted

/-! One choice of mesh and exponent works for every finite reading. Each sum gives the same compensated high table. -/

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

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def Alphabet (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν S p Q 1)
    (X : Calibration.High.Supply κ Q Δ l d u η) (D H q c : ℝ) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] {b : ℕ} {L : Experiment.Layout b}
    {I : Finset L.Index} {P : Reference.Sensor (Field 2) Z}
    (O : Finset ↥I → Set (Point 2)), (∀ J, Watches P (raw I J) (O J)) →
    ∀ (u₀ r₀ : ℝ) (V : Finset Site),
    ∃ f : ∀ J : Finset ↥I, Fiber X.F u₀ r₀ V → (↥(raw I J) → Z) → ℝ,
      Signed P (normalizedLaw Q) c f ∧ ∀ J x,
        (∑ i, f J x i) = Flow.value X.F.cost X.F.period_pos X.o η.width x.val ∧
          Reads hν m Δ X.k X.F.ratio.val D H q (O J) P X.m.a x.val (f J x)

theorem Prepared.signed (h : Prepared hν S p X)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ c > (0:ℝ), ∃ D H q, ∃ m : Mesh ν S p Q 1, Alphabet hν m X D H q c := by
  obtain ⟨D,H,q,hD,hpaid,hH,hq,hprice,he⟩ := h
  let c := max 1 (max D (X.m.a * H))
  have hc : 0 < c := one_pos.trans_le (le_max_left _ _)
  have hm : max D (X.m.a * H) ≤ Real.exp c := by
    refine (le_max_right 1 _).trans (le_trans ?_ (Real.add_one_le_exp c))
    exact le_add_of_nonneg_right zero_le_one
  have hh : Rate X.F X.m.a c D H q :=
    ⟨X.m.positive,hc.le,(le_max_left _ _).trans hm,(le_max_right _ _).trans hm,hq,
      zero_le_one.trans hD,hpaid,hprice,zero_le_one.trans hH⟩
  obtain ⟨m⟩ := Mesh.exists hQ zero_le_one
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have ht := Equator.Rigid.axialUnit_limit hν hS hp m.vanishing m.law (hg.unit hν hS hp hQ)
  refine ⟨c,hc,D,H,q,m,?_⟩
  intro Z _ _ b L I P O ho u₀ r₀ V
  choose f hf hr using fun J =>
    readings (Φ := X.F) X.valid.sound he hS hp m ht.1 (ho J) X.m.a u₀ r₀ V
  refine ⟨f,⟨hf,fun J w => (hr J w).high hh (ho J),fun J w => (hr J w).low hh,
    fun w hw => (hr ∅ w).origin hw (Table.value_one hν hS hp hQ)⟩,
    fun J w => ⟨?_,hr J w⟩⟩
  rw [(hr J w).total,X.stable η,Calibration.High.weight,Flow.reference_eq w.property.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
