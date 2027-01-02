module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Axis

/-! Record all measurements of one visit before changing the depth, direction, or order. The sparse table may use a wider time window than the inverse measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

open Critical Filter Reference PowerSeries WordJet Asymptotics
open Meet (PositiveScale BoundedCoeff window depth)
open Meet.Weight (actual Room)
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Actual Potential Network
open Selection.Path (origin)
open Selection.Path.Series (Family)
open Selection.Path.Move (Translates)
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report (layers)
open Lag.Recenter (row Follows Span)
open Lag (marks volume)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    {d : Directions p B} {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × Test.Dual A))} {δ : ℕ → X}
    {N : ℕ → ℕ}

def localTable (p : Potential.Profile v g w Z D hκ r f S χ) (t : ℕ) :=
  Lag.Panel.localWords (Test.sample (Z t) (positive (p.hz t) hκ)).law
    (measured_rows (Jet.row p.R p.F) t)

structure Data (d : Directions p B) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × Test.Dual A)))
    (δ : ℕ → X) (J : ℕ → ℝ) (N : ℕ → ℕ) : Prop where
  speed : PositiveScale g w
  broad : Depth.Common g w J
  late : g ≤ atTop
  uniform : Depth.Uniform g w 4
  nonneg : ∀ n, 0 ≤ w n
  next : (fun t => w (t+1)) =O[g] w
  wide : J ≤ fun t => (Actual.Integrability.cap S t:ℝ)
  source : ∃ A₀ T, Room g w A₀ T ∧ Magnetic.Word.Trace.Source g T v.K (layers Z) U
  baseline : ∀ t, TreeJet.Baseline U t 0
  at_zero : ∀ t Y a, origin (U 0 Y a t) = entries (Z t) Y a
  law : ∀ k, ∀ᶠ t in g, SameLaw p U t k
  panel : ∀ᶠ s in g, ∀ j : ℕ, j ≤ N s → 1 ≤ j →
    Lag.Panel.Same (Actual.Window.direction R (fun _ => -(j:ℤ)) s)
      U (localTable p (move (-(j:ℤ)) s)) s j
  rebased : Lag.Panel.Rebased g w id d δ
  prices : Invoice g N m mark U
  compared : Switched g w δ m mark U
  room : ∃ P, Room g w P N ∧ Room g w (P ∘ (· + 1)) (N ∘ (· + 1))
  growth : Meet.Trajectory.Growth g (fun n => layer (R n))
  zero : ∀ n, R n 0 = 0
  small : δ =O[g] w
  motion : ∃ V : Selection.Path.Series.Family ℕ X X,
    Follows g w J R V ∧ BoundedCoeff g V ∧ (∀ t, origin (V t) = δ t) ∧
    Tendsto (fun n => origin (V n).derivSeries) g (𝓝 0) ∧
    Translates g w δ V (fun t => V (t+1))

theorem Data.shifted (h : Data d mark U R δ J N) : Tendsto (· + 1) g g :=
  Contact.shifted h.speed h.broad le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
