module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Applied.Measured

/-! Read the physical columns and all marked stationary points from the pressure estimate for this one sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record

open Critical Filter MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Joining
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
variable [Nonempty κ]

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]
    {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {a : x.Session} {t : a.Record}
    (z : t.Sheet)

open Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart (Columns)
open Equator.Rigid (normalizedLaw)
open Radial.Magnetic.Word.Contact (stationaryPoint)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (Chosen)
open Meet.Restart.Tagged (reader)
open Letter.Packet.Field (rebase)

local notation "Δ₀" => dimension p Q
local notation "e₀" => x.s.setup.orthonormalBasis.toBasis.equivFunL
local notation "φ₀" => fun y : Modes x.v => fun i => t.b i (e₀ y)
local notation "set₀" => Set.ofPred (fun y : Modes x.v => (fun i => t.b i (e₀ y)) = 0)
local notation "small₀" => 𝓝[Set.ofPred (fun y : Fin x.s.rank → ℝ => (fun i => t.b i y) = 0)] 0
local notation "rows₀" => Radial.Magnetic.Trace.table x.s.setup.orthonormalBasis.toBasis t.c t.U
local notation "reader₀" => rebase Q x.c (reader x.h x.ψ x.ξ)
local notation "src₀" => fun y : Modes x.v =>
  Reference.line (Spherical.Moment.generate (z.V.kernel (e₀ y)))
local notation "deg₀" => z.V.exponent ∘ e₀
local notation "family₀" => Reference.Family x.v.K x.s.coordinates.detector φ₀
  (fun _ => reader₀) src₀ rows₀

structure Sheet.Report where
  Φ : family₀
  initial : Φ.letter 0 = x.v.q
  columns : Columns (𝓝[set₀] 0) Q Δ₀ x.v reader₀ Φ.field deg₀ Φ.letter src₀ rows₀
  p₀ : Seminorm ℝ (SpinTest 2)
  C : ℝ
  physical : ∀ᶠ y in 𝓝[set₀] 0, Spherical.Physical Q p₀ C (src₀ y) (Φ.field y)
    (z.V.kernel (e₀ y)) (z.V.exponent (e₀ y))
  data : ∀ᶠ y in 𝓝[set₀] 0, Spherical.Data (Φ.field y)
    (z.V.kernel (e₀ y)) (z.V.exponent (e₀ y))
  amplitude : ∀ᶠ y in 𝓝[set₀] 0, z.V.kernel (e₀ y) 2 ![0,0] ![0,Pi.single 0 1] = 1

theorem Sheet.report
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    {p₁ : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    (hcal : ∀ᶠ y in small₀, Spherical.Pressure.Calibrated (normalizedLaw Q) p₁ C
      (Spherical.Moment.generate (z.V.kernel y))) :
    Nonempty z.Report := by
  obtain ⟨_,hsmall,_⟩ := Radial.Magnetic.Spin.measured hν hS hp hw hQ
  have hdim : dimension p Q < 1 := hsmall.trans (by norm_num)
  obtain ⟨Φ,hΦ,hcol,hphys,hdata,hamp⟩ := Chosen.measured L x.s x.W ω t.T z.V x.chosen
    x.witness x.gap x.cost x.wider hS hp hQ hdim x.cell.covariant x.entry_pos x.seed x.cubic
    x.index x.width_eq x.smooth hs x.first t.spacious t.points t.right t.printed t.initial
    t.generates t.analytic t.registered x.positive hw a.admits hcal
  exact ⟨⟨Φ,hΦ,hcol,p₁,C,hphys,hdata,hamp⟩⟩

variable {z} (q : z.Report)

omit [Nonempty κ] in
theorem Sheet.Report.points {l : Filter ℕ} (u : ℕ → Modes x.v) (hu : Tendsto u l (𝓝 0))
    (hu₀ : ∀ i, ‖u i‖ ≤ q.Φ.radius ∧ (φ₀) (u i) = 0) :
    ∀ᶠ i in l, ∀ β ≥ ω.inner.val, ∀ j : t.T.frame.Tone,
      ∃ r : Radial.Magnetic.Word.Contact.Realization t.T.book j,
        r.point = stationaryPoint (z.V.kernel (e₀ (u i))) (z.V.exponent (e₀ (u i))) t.T.book j ∧
        t.T.frame.widen ω.inner.val β (t.Z (e₀ (u i))) j =
          (Radial.Magnetic.Word.Layer.load t.T.frame β j)⁻¹ * r.value :=
  z.real q.Φ.field q.data u hu (Filter.Eventually.of_forall fun i => (hu₀ i).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
