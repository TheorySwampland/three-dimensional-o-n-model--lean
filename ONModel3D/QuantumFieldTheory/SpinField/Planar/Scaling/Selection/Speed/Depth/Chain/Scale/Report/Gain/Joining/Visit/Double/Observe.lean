module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Double.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Response

/-! Compare both restart and stationary graphs against the same physical response at any admissible intermediate width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling

open Filter MeasureTheory NonGaussian Critical Reference Meet Residue
open Actual.Bridge (Calibration)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open Network.Flow (Wide)
open Network.Flow.Mark (Book gram)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (scalar complexSeries)
open Selection.Layer (displacement restartDisplacement)
open Meet.Weight (actual threshold)
open scoped Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {Q : FieldLaw 2} {Δ : ℝ} {m n : ℕ} {V : Model Q Δ m (A × Tag.Bits)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {d : ℝ} {hd : 0 < d}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {s : Stationary V}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)} {f : ℕ → Actual.Update.Layers (A × Tag.Bits)}
    {C : Calibration hν ε δ M s l w Z hd r f}

local notation "D" => s.coordinates.detector
local notation "b" => s.setup.orthonormalBasis.toBasis
local notation "X" => Modes V
local notation "J₀" => MvPowerSeries (Fin s.rank) ℝ
local notation "f₀" => (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i))

variable [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader (A × Tag.Bits)} {src : Modes V → Source}
    {c₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {Y : (Fin s.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    {Φ : Reference.Family V.K s.coordinates.detector φ sensor src
      (Trace.table s.setup.orthonormalBasis.toBasis c₀ Y)}
    {htab : Trace.TableData s.coordinates.drift (MvPowerSeries.subst s.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates s.setup.dynamics.Q) c₀ Y}
    (a : C.Reading J n Φ htab)
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Network.Flow.Frame κ}
    {c : Book κ} {α η K : ℝ} {g : ℕ} {G : Arm.Rate}
    {R : ℕ → F.Tone → ℝ} {z₀ : ℕ → Network.Table.Map F.Tone}
    {W : (Fin s.rank → ℝ) → Network.Table.Map F.Tone}
    {T : Network.Flow.Family → MvPowerSeries (Fin s.rank) ℝ} {γ β : Wide}
    {ψ : Group3 →* Equiv.Perm A}

local notation "p" => Profile.sample (Survey.sample V g 4) (C.words J a.R)
local notation "graph" => Short.read c.unit c.base c.left c.right p
local notation "shift" => Meet.Posterior.Base.drift (C.base J)
  (Meet.Detection.Cylinders.operator (Meet.Reading.Tests.cylinders (Actual.Test.tests (A × Tag.Bits))) D) a.R
local notation "x₀" => displacement D (layers Z)

set_option maxHeartbeats 900000
set_option maxRecDepth 2048

theorem observe [l.NeBot]
    (h : V.U.letter = bits ψ) (hp : 0 < entry V.system V.W 0 0)
    (hJ : Depth.Common l w J') (hn : ∀ᶠ i in l, Meet.Weight.actual w J' i ≤ Meet.Weight.actual w J i)
    (hv : Survey.Verified V) (hg : 0 < g) (hε : 8 ≤ (g:ℝ)*η)
    (u : Fields s.coordinates α) (hu : u.seed = Seed.physical V h hp) (hα : Δ < α)
    (hF : F.period = (width m:ℝ)) (hτ : c.unit.val ≤ 1)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hmargin : Geometry.Margin η c.inner c.outer) (hends : F.ends = c.ends)
    {V₀ : Module.End J₀ (κ → J₀)} (hV : ∀ y, gram F u.form (V₀ y) = y)
    (hT : c.Printed u.form V₀ F T)
    (hcost : G.C * (G.T+G.T) ≤ F.cost) (hprice : G.r ≤ Network.Flow.markPrice F.ratio.val)
    (hbound : ∀ᶠ i in l, ∀ t, F.size t ≤ Meet.Weight.threshold w J' i → |R i t| ≤ Layer.load F 0 t)
    (hW : AnalyticAt ℝ W 0)
    (hI : ∀ t, complexSeries _ (scaled F T γ.val t) - scalar (fun y => W y t) ∈ forceIdeal f₀)
    (ha : Contact.Factors l F c.base c.inner c.outer (Meet.Weight.threshold w J') (Meet.Weight.actual w J')
      (Short.slot c.unit c.base c.left c.right p) R G K)
    (hγ : γ.val < β.val)
    (hz : Layer.Records l F β.val (Meet.Weight.threshold w J') R z₀)
    (hnext : let y := restartDisplacement D (layers Z)
      Contact.Reports l y (scale y w n) F c.base β.val c.inner c.outer graph (fun i => z₀ (i+1)))
    (hx : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ᶠ i in l, φ (x i) = 0) →
      let y := fun i => (D).read (Φ.letter (x i)) - (D).read (layers Z i 0)
      Contact.Reports l y (scale y w n) F c.base β.val c.inner c.outer graph
        ((F.widen γ.val β.val ∘ W ∘ (b).equivFunL) ∘ x)) :
    Nonempty (Observed l w J' F β R z₀ graph K b f₀ φ
      (F.widen γ.val β.val ∘ W ∘ (b).equivFunL) (D).read V.K.push x₀ shift) := by
  obtain ⟨hZ,hi⟩ := widen_force (α := γ) (β := β) (F := F) (T := T)
    (f := f₀) hγ.le hW hI
  have hβ := lt_of_le_of_lt γ.nonneg hγ
  obtain ⟨v,he,hr,hy,hy',hw,had,had'⟩ :=
    Contact.joint (A := A) (s := s.setup) (a := s.coordinates) (v := V)
      (E := Actual.Test.Space (A × Tag.Bits)) (V := X) (B := Actual.Test.tests (A × Tag.Bits))
      (F := F) (c := c) (α := α) (ε := η) (β := β.val) (γ := γ.val) (C := K)
      (g := g) (G := G) (R := R) (z₀ := z₀) (Z := F.widen γ.val β.val ∘ W) (W := W) (T := T)
      (t := C.base J) (l := l) (l₀ := l) (J := J') (w := w) (q := n) (Y₀ := a.R)
      (z := layers Z) (Z₀ := C.samples) (Λ := Meet.Reading.cubes) (P := a.P)
      (sensor := sensor) (src := src) (f := φ) (Y := Trace.table b c₀ Y)
      h hp Φ (a.approach.narrow hn) (a.response.narrow hn) a.limits a.common a.zero a.step
      C.order le_rfl a.limit a.depth C.axis.speed hJ a.bound a.error a.restart
      hv hg hε u hu hα hF hτ hA hB hmargin hends hV hT hβ hcost hprice hz hbound hZ hγ
      hW.continuousAt (Eventually.of_forall fun _ => rfl) hi ha hnext
      (fun x ht hh => ⟨a.stationary x ht hh,hx x ht hh⟩)
  exact ⟨v,hz,he,hr,hy,hy',hw,had,had'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling
end
