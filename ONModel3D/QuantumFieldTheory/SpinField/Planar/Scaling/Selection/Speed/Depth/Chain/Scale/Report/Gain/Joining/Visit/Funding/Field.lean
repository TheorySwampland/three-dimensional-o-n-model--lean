module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Alignment
import Mathlib.Tactic.Linarith

/-! A display used again at a larger letter period measures the field of that larger experiment. The graph support and the spectral gap belong to the original display. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase Model)
open Chain.Scale.Report.Gain.Ladder (tri width_tri)
open Chain.Scale.Cap.Physical (Stationary Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Anchored FieldFamily)
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
  (Quote Display Register Block outerProtection)
open scoped Classical Topology

set_option maxHeartbeats 3800000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000
open Network
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)
open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (Modes period_basis)
open Acceleration.Start.Realization.Probe (Driven)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k M k₀ : ℕ} {σ C₀ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

local notation "Δ₀" => dimension p Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "trial" => MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A
local notation "base₀" => BaseTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ A

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}
    {x₀ : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k₀}

open Precision.Seed.Bare.Rooted (field_family)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen_finite)
variable [Nonempty κ] {s : x.Session} {t : s.Record} (z : t.Sheet)
    {y : OrthonormalBasis (Fin x.s.rank) ℝ (fixedEigen (Spectrum.measured hν hS hp hw hQ).system (Spectrum.measured hν hS hp hw hQ).orthogonal 3)}
    (hy : x.s.setup.orthonormalBasis = y) {A₀ A₁ : ℝ}
    (B : Display hν S p (Spectrum.measured hν hS hp hw hQ) y M (L.a*k₀) A₀ A₁ C₀)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (hk : 0 < k₀)
    (hpow : ∃ l > (0:ℕ), width (tri (L.a*k)) = (3^(L.a*k₀))^l)
    {μ : Wide} (hm : 0 < μ.val) (hu : μ.val < ω.outer.val)

variable {ι' : Type} [Fintype ι']
    {D : Module.End (MvPowerSeries (Fin x.s.rank) ℝ) (Fin B.n → MvPowerSeries (Fin x.s.rank) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin x.s.rank) ℝ}
    {f : (Fin x.s.rank → ℝ) → Table.Map B.t.frame.Tone}

local notation "dc₀" => x.s.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "φ₀" => fun y : Modes x.v => fun i => t.b i (dc₀ y)

include hy hs hk hpow hm in
theorem measure_again (hgap : Calibration.High.Supply.Gap σ Q Δ₀ B.d)
    {l : ℕ} (hl : 0 < l) (hF : FieldPrint B.t x.W D Y)
    (hf : ∀ n, FieldChart B.t B.J x.W D Y n μ f)
    (r : z.Report) (π : (ι' → ℝ) → Modes x.v) (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0) :
    ∀ᶠ b : ℝ in 𝓝 0, ∀ i : Experiment.Direction (φ₀) π,
      let u := π (b • i.val)
      let w := dc₀ u
      Nonempty (Orbit.Measured B.t (B.X.atWidth μ (hu.le.trans ω.small)) hgap l
        (B.J.move (f w)) (f w) (r.Φ.field u) (z.V.kernel w) (z.V.exponent w)) := by
  subst y
  let _ := fixedEigen_finite x.v.system x.v.orthogonal 3
  obtain ⟨n,hn,he⟩ := hpow
  have hβ : 3^(L.a*k₀) = (3^L.a)^k₀ := pow_mul (3:ℕ) _ _
  have hd : 3 ≤ B.d := by linarith only [B.height,Nat.cast_nonneg (α := ℝ) M]
  refine Orbit.along_protected (p₁ := r.p₀) (C := r.C) (P₀ := r.Φ.field) L x.s x.W B.t
    hS hp hQ x.smooth hs x.cubic hk hβ hn he ω.small x.first B.J z.V dc₀ hm hu hw rfl
    hgap hd x.gap hl t.generates t.analytic hF hf ?_ π hπ hz
  filter_upwards [r.columns.real,r.physical] with y h₁ h₂
  exact ⟨h₁.magnetic,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
