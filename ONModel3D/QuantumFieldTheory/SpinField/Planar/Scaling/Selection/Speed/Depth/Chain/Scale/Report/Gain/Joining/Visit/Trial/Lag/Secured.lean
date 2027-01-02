module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Run.Secured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Actual

/-! Use the physical frame and the sensor from a single visit. The
seed labels are exactly the signed microscopic markers scaled by the
inverse entry of this trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record

open Critical Filter MeasureTheory NonGaussian
open Equator.Law (dimension)
open Network
open Network.Flow (Spectrum Wide)
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout Modes)
open Radial.Magnetic.Word
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}

open Chain.Scale.Cap.Physical (CutWidths)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]
    {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {a : x.Session} (t : a.Record)

local notation "Δ₀" => dimension p Q
local notation "m₀" => tri (L.a*k)
local notation "s₀" => Real.log (width 1)
local notation "ℓ₀" => Real.log (width m₀)
local notation "g₀" => Chain.axis ν S p Q m₀ 1
local notation "Z₀" => Lookup.letters hν S x.h x.ψ x.ξ x.g m₀ ((width m₀:ℝ)^Δ₀) x.t x.D 1
local notation "D₀" => Selection.Layer.displacement x.s.coordinates.detector (Chain.Scale.Report.layers Z₀)
local notation "w₀" => Radial.Measured.cost D₀ (Speed.cost a.G a.β s₀ ℓ₀) 1

open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report (layers)
open scoped Chain.Scale.Nearby

attribute [local instance] Chain.Scale.Cap.Physical.Template.book_finite

variable [FiniteDimensional ℝ (Modes x.v)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes x.v → H} {sensor : Modes x.v → Reference.Reader (A × Tag.Bits)} {src : Modes x.v → Reference.Source}
    {c : Letter.Pattern (A × Tag.Bits) → ℝ} {Y₀ : (Fin x.s.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    {n : ℕ} {Φ : Reference.Family x.v.K x.s.coordinates.detector φ sensor src
      (Radial.Magnetic.Trace.table x.s.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Radial.Magnetic.Trace.TableData x.s.coordinates.drift (MvPowerSeries.subst x.s.coordinates.inverse ∘
      Letter.Center.Test.words x.v.estimates x.s.setup.dynamics.Q) c Y₀}
    (b : a.C.Reading a.J n Φ hT)

open Fold

local notation "word₀" => a.C.words a.J b.R
local notation "N₀" => Meet.Weight.actual w₀ a.J'
local notation "mark₀" => Radial.Magnetic.Word.Seed.mark x.v

theorem secured (p₀ : t.Price)
    (d : Potential.Directions (Potential.Exact.profile a.C) x.s.setup.orthonormalBasis)
    {Y : ℕ → Modes x.v → Modes x.v → Lag.Band.Field κ}
    (hy : Lag.Cross.Paired g₀ N₀ x.v.K t.T.frame t.T.book mark₀ word₀
      (fun s j => Lag.charge d b.R s j) Y) (o : ℕ) :
    Lag.Band.Secured g₀ N₀ Y t.T.frame o := by
  obtain ⟨α,C,_,_,hg,_⟩ := id x.correct
  have hm : 1 < width m₀ := Nat.one_lt_cast.mp (t.T.frame.period_gt.trans_eq t.T.period)
  have hB := one_lt_pow₀ hm t.depth.ne'
  have hh : 3 < 3 + 6 * L.δ := lt_add_of_pos_right _ (mul_pos (by norm_num) L.positive.1)
  exact Relay.Record.Run.secured (Λ := Q) (w := 44) (A := A) (m := m₀)
    (l := g₀) (T := N₀) (F := t.T.frame) (t₀ := p₀.G) (ε := p₀.α)
    (q := layers Z₀) (U := word₀) (Y := Y) (V := fun s j => Lag.charge d b.R s j)
    hν x.correct (inv_pos.mpr x.entry_pos) hm x.v.interior hg (a.inputs b) x.marked
    t.T.book E L.R L.mass L.cost hB hh o p₀.ρ (t.sampled b) p₀.geometry L.small.le
    p₀.small (charged b d o) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
