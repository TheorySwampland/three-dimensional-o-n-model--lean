module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

/-! Keep the polynomial on each actual drawing. The bound for bounded exterior tests uses the high mark gain while the local replacement pays a separate constant per mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

def reading (Q : FieldLaw 2) (Δ : ℝ) (k : Kit κ) (B : ℝ) (x : Data s) : Table :=
  ∏ i ∈ kids B x none, tree (normalizedKernel Q) Δ k B x (Fintype.card (Branch s)) i

def region (B : ℝ) (x : Data s) : Set (Point 2) :=
  ⋃ i ∈ kids B x none, Ball (center x (first i)) (extent B x i)

def Clear (B : ℝ) (x : Data s) (O : Set (Point 2)) : Prop :=
  ∀ i : Branch s, ∀ y ∈ O, 4 * extent B x i ≤ dist y (center x (first i))

def Replaced (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (T : Table) (U : Set (Point 2)) (M : ℝ) : Prop :=
  ∀ m : Mesh ν S p Q 1, ∀ᶠ j in atTop,
    Local ν (position (m.spacing j) ⁻¹' U) (m.read hν T j) M

structure Estimate (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (k : Kit κ) (A B D H q : ℝ) : Prop where
  clean : ∀ {s : Shape} (x : Data s), Valid A B x → reading Q Δ k B x ∈ Clean (region B x)
  low : ∀ {s : Shape} (x : Data s), Valid A B x →
    Replaced hν S p Q (reading Q Δ k B x) (region B x) (D^endpoints s * H^marks s)
  high : ∀ {s : Shape} (x : Data s), Valid A B x →
    ∀ {O : Set (Point 2)}, Clear B x O → ∀ (m : Mesh ν S p Q 1) {Y : Field 2 → ℝ},
      Cylinder O Y → (∀ ω, |Y ω| ≤ 1) → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        |Zoom.response ν S (axialUnit hν) m.spacing (m.read hν (reading Q Δ k B x)) Y j| ≤
          D^endpoints s * q^marks s + ε

open Network.Eliminate (low)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {l d u : ℝ}
    [FiniteDimensional ℝ (low Q Δ l)] {η : Flow.Wide}

def Prepared (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (X : Calibration.High.Supply κ Q Δ l d u η) : Prop :=
  ∃ D H q : ℝ, 1 ≤ D ∧ D ≤ X.F.cost ∧ 1 ≤ H ∧ 0 ≤ q ∧
    X.m.a * q ≤ Flow.markPrice X.F.ratio.val ∧
    Estimate hν S p Q Δ X.k X.F.protect X.F.ratio.val D H q

theorem Prepared.one {X : Calibration.High.Supply κ Q Δ l d u η}
    (h : Prepared hν S p X) : 1 ≤ X.F.cost := by
  obtain ⟨D,_,_,hD,hd,_⟩ := h
  exact hD.trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
