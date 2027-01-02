module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Development
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Uniform

/-! Choose the common price before testing the analytic parameterization
on its real stationary lines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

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
    {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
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
local notation "U₀" => (32 * (L.A * ((width (tri (L.a*k))):ℝ)))

open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)

variable {x} {a₀ : x.Session} {r₀ : a₀.Record} (z : r₀.Sheet)
    {n l j : ℕ} {P d u a b cost : ℝ} [FiniteDimensional ℝ (low Q (dimension ψ Q) P)]
    {e₁ : OrthonormalBasis (Fin n) ℝ (low Q (dimension ψ Q) P)}
    {q₁ : OrthonormalBasis (Fin l) ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal P)}
    {c₀ : Fin n → Label a b →₀ ℝ} {d₀ : Fin n → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template (Spectrum.measured hν hS hp hw hQ) e₁ q₁ x.s.setup.orthonormalBasis
      a b L.A (width (tri (L.a*k))) j c₀ d₀ cost)
    {X : Supply (Fin n) Q (dimension ψ Q) 3 d u θ₁}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {kit : Atlas.Column.Kit X.F u (dimension ψ Q) θ₁} (c : Atlas.Column.Selected X kit)

local notation "I₀" => (Fin x.s.rank → ℝ)
local notation "R₀" => MvPowerSeries (Fin x.s.rank) ℝ
local notation "small₀" =>
  𝓝[Set.ofPred (fun y : Fin x.s.rank → ℝ => (fun i => r₀.b i y) = 0)] 0


open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (period_basis)
open Acceleration.Start.Realization.Probe (Driven)

variable {t J c} (a₁ : Window t J c
      (𝓝[Set.ofPred (fun y : Fin x.s.rank → ℝ => (fun i => r₀.b i y) = 0)] 0) z.V.kernel z.V.exponent)

open Registration (Model)

variable {z a₁} {pair : Companion t d u θ₁ a₁.U} {M : Model t.frame}
    (g : Development z a₁ pair M)

local notation "φ₀" => fun y : Fin x.s.rank → ℝ => fun i => r₀.b i y

structure StationaryCurve (C : ℝ) (γ : ℝ → I₀) : Prop where
  zero : γ 0 = 0
  analytic : AnalyticAt ℝ γ 0
  near : Tendsto γ (𝓝 0) small₀
  true_chart : Orbit.OnArc.{0} pair.strong g.J' z.V r₀.b a₁.μ
    (g.within.le.trans ω.small) g.x' γ
  price : PricedCurve g.B g.B' (g.J'.move ∘ g.x') C γ

theorem Development.curves {ι₀ : Type} [Fintype ι₀] (π : (ι₀ → ℝ) → I₀)
    (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0) :
    ∃ C ≥ (1:ℝ), ∀ v : Experiment.Direction (φ₀) π,
      StationaryCurve g C (fun t : ℝ => π (t • v.val)) := by
  have h := (g.J'.move.analyticAt _).comp (g.chart' 0).1.weak.analytic
  obtain ⟨C,hC,hc⟩ := uniform_price g.first.analytic g.second.analytic h hπ hz
  refine ⟨C,hC,?_⟩
  intro v
  obtain ⟨h₀,ha,ht⟩ := along r₀ π hπ hz v
  exact ⟨h₀,ha,ht,g.faithful _ h₀ ha,hc v.val v.property.1⟩

theorem StationaryCurve.stationary {γ : ℝ → I₀} {C : ℝ}
    (b : StationaryCurve g C γ) :
    ∀ᶠ y : ℝ in 𝓝[≠] 0, (fun i => r₀.b i (γ y)) = 0 := by
  have hh : ∀ᶠ y in small₀, (fun i => r₀.b i y) = 0 := self_mem_nhdsWithin
  exact (b.near.eventually hh).filter_mono nhdsWithin_le_nhds

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
