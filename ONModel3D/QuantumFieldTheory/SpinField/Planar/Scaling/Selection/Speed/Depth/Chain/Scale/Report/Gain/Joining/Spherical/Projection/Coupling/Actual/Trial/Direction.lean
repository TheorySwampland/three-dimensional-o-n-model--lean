module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Direction

/-! Test the stationary pressure on all unit directions of one analytic
parameterization. The time neighborhood is fixed before the direction. -/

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

variable {x} {a₀ : x.Session} (r₀ : a₀.Record)
local notation "I₀" => (Fin x.s.rank → ℝ)
local notation "φ₀" => fun y : Fin x.s.rank → ℝ => fun i => r₀.b i y
local notation "small₀" =>
  𝓝[Set.ofPred (fun y : Fin x.s.rank → ℝ => (fun i => r₀.b i y) = 0)] 0

theorem directions {P : I₀ → Prop}
    (h : ∀ {ι₀ : Type} [Fintype ι₀] (π : (ι₀ → ℝ) → I₀), AnalyticAt ℝ π 0 → π 0 = 0 →
      ∀ᶠ y : ℝ in 𝓝 0, ∀ v : Experiment.Direction (φ₀) π, P (π (y • v.val))) :
    ∀ᶠ y in small₀, P y := by
  refine Experiment.Direction.lift (φ := φ₀) r₀.analytic ?_ h
  exact funext (r₀.generates.zero fun i => by
    rw [UniqueCFT.Rigidity.Arc.complexSeries_constant,x.s.coordinates.experiment.zero,
      Complex.ofReal_zero])

theorem along {ι₀ : Type} [Fintype ι₀] (π : (ι₀ → ℝ) → I₀)
    (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0) (v : Experiment.Direction (φ₀) π) :
    let γ := fun y : ℝ => π (y • v.val)
    γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ Tendsto γ (𝓝 0) small₀ := by
  intro γ
  have h₀ : γ 0 = 0 := by rw [show γ 0 = π ((0:ℝ) • v.val) from rfl,zero_smul,hz]
  have ha : AnalyticAt ℝ γ 0 :=
    hπ.comp_of_eq (((ContinuousLinearMap.id ℝ ℝ).smulRight v.val).analyticAt _) (zero_smul ℝ v.val)
  refine ⟨h₀,ha,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · have h := ha.continuousAt.tendsto
    rwa [h₀] at h
  exact v.property.2

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
