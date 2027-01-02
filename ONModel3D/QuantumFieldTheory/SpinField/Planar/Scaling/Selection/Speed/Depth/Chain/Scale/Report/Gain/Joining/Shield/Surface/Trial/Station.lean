module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Uniform

/-! Measure two templates at independent widths using a single adjacent pair of jets and one physical curve. The template period may be any compatible power of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual

open Filter Network Network.Flow Critical NonGaussian Stress MeasureTheory
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Equator.Law (dimension)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri width_tri)
open Chain.Scale.Cap.Physical (Layout CutWidths)
open Chain.Lookup.Symmetry.Interval.Leg (MeasuredTrial)
open scoped Topology Classical

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : ψ ≠ 0}
    {hQ : Q ∈ clusterLaws ν S ψ} {hw : Equator.Rigid.Measured ν S ψ}
    [FiniteDimensional ℝ (low Q (dimension ψ Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension ψ Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Chain.Scale.Cap.Physical.Layout hν S ψ (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : Chain.Scale.Cap.Physical.CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension ψ Q) 3)]
    (x : Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k)

local notation "Δ₀" => dimension ψ Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "β₀" => width (tri (L.a*k))

open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)
open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (period_basis)
open Acceleration.Start
open Acceleration.Start.Realization.Probe (Driven periodRoom Sampled station_above)
open Letter.Period.Magnetic.Insertion.Physical (Station)
open Letter.Period.Magnetic.Germ (specialize)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open scoped Matrix

variable {a₀ : x.Session} {r₀ : a₀.Record} (z : r₀.Sheet)
    {n l j β : ℕ} {P d u a b L₁ L₂ cost : ℝ} [FiniteDimensional ℝ (low Q (dimension ψ Q) P)]
    {e₁ : OrthonormalBasis (Fin n) ℝ (low Q (dimension ψ Q) P)}
    {q₁ : OrthonormalBasis (Fin l) ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal P)}
    {c₀ : Fin n → Label a b →₀ ℝ} {d₀ : Fin n → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template (Spectrum.measured hν hS hp hw hQ) e₁ q₁ x.s.setup.orthonormalBasis
      a b L₁ β j c₀ d₀ cost)
    (t' : Grade.Template (Spectrum.measured hν hS hp hw hQ) e₁ q₁ x.s.setup.orthonormalBasis
      a b L₂ β j c₀ d₀ cost)

local notation "I₀" => (Fin x.s.rank → ℝ)
local notation "R₀" => MvPowerSeries (Fin x.s.rank) ℝ
local notation "Z₀" => x.s.coordinates.drift

variable {η μ : Wide} (hη : η.val ≤ 1/10) (hμ : μ.val ≤ 1/10)
    (D D' : Module.End (MvPowerSeries (Fin x.s.rank) ℝ) (Fin n → MvPowerSeries (Fin x.s.rank) ℝ))
    (Y Y' : Flow.Family → MvPowerSeries (Fin x.s.rank) ℝ)
    (f : (Fin x.s.rank → ℝ) → Table.Map t.frame.Tone) (f' : (Fin x.s.rank → ℝ) → Table.Map t'.frame.Tone)
    (B B' : (Fin x.s.rank → ℝ) → (Fin x.s.rank → ℝ) →L[ℝ] (Fin x.s.rank → ℝ))
    {l₀ : Selection.Return.Local.Level x.s.setup x.s.outer 3}
    (p₀ : Selection.Return.Local.Projection l₀)
    (γ : ℝ → (Fin x.s.rank → ℝ)) (m : ℕ)

structure DualStation where
  weak_formal : FieldPrint t x.W D Y
  strong_formal : FieldPrint t' x.W D' Y'
  φ : QuotientRing (Fin x.s.rank) Z₀ (m+1) →ₐ[ℝ] RealJet m
  ψ₁ : QuotientRing (Fin x.s.rank) Z₀ (m+2) →ₐ[ℝ] RealJet (m+1)
  projects : ∀ v, specialize φ v = Jet.project m (specialize ψ₁ v)
  sampled : Sampled γ ψ₁
  weak : Station p₀ x.s.neutral x.W (Nat.le_succ m) φ ψ₁ (periodRoom t hη)
    t.result.solution (t.gain.down ∘ f) (period_basis x.W x.s.neutral (m+1) t)
  weak_book : weak.sheet.book = t.book
  weak_print : weak.Printed D Y
  strong : Station p₀ x.s.neutral x.W (Nat.le_succ m) φ ψ₁ (periodRoom t' hμ)
    t'.result.solution (t'.gain.down ∘ f')
      (period_basis x.W x.s.neutral (m+1) t')
  strong_book : strong.sheet.book = t'.book
  strong_print : strong.Printed D' Y'
  k : ℕ → Jet ℂ m
  calibrated : let _ := t.nonempty; Aperture.Calibrated weak k
  k' : ℕ → Jet ℂ m
  calibrated' : let _ := t.nonempty; Aperture.Calibrated strong k'
  first : (Letter.Period.Separated.along (Nat.le_succ m) φ).mapMatrix
      (period_basis x.W x.s.neutral (m+1) t) *ᵥ
        Letter.Period.Magnetic.Insertion.velocity x.s.coordinates ψ₁ =
    fun i => Realization.Probe.jet m (fun y => Realization.Probe.velocity B γ y i)
  second : (Letter.Period.Separated.along (Nat.le_succ m) φ).mapMatrix
      (period_basis x.W x.s.neutral (m+1) t') *ᵥ
        Letter.Period.Magnetic.Insertion.velocity x.s.coordinates ψ₁ =
    fun i => Realization.Probe.jet m (fun y => Realization.Probe.velocity B' γ y i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual
end
