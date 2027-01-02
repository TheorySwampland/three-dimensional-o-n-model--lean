module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Guard.Along
import Mathlib.Tactic.Linarith

/-! Evaluate the selected high chart on every stationary direction of the same lift, over the original real physical family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired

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
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen_finite)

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

variable [Nonempty κ] {a : Paired x q M} {s : x.Session} {t : s.Record} {z : t.Sheet}
    (v : Motion a z) {ι' : Type} [Fintype ι']

local notation "dc₀" => x.s.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "φ₀" => fun y : Modes x.v => fun i => t.b i (dc₀ y)

theorem Motion.measured
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    {P₀ : Modes x.v → FieldLaw 2} {p₁ : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    (hphys : ∀ᶠ y in 𝓝[{y | (φ₀) y = 0}] (0:Modes x.v),
      let G := Reference.line (Spherical.Moment.generate (z.V.kernel (dc₀ y)))
      Reference.Generates G (P₀ y) ∧
      Spherical.Physical Q p₁ C G (P₀ y) (z.V.kernel (dc₀ y)) (z.V.exponent (dc₀ y)))
    (π : (ι' → ℝ) → Modes x.v) (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0) :
    ∀ᶠ b : ℝ in 𝓝 0, ∀ i : Experiment.Direction (φ₀) π,
      let u := π (b • i.val)
      let w := dc₀ u
      Nonempty (Orbit.Measured a.B.t a.R.supply a.R.gap a.R.k
        (a.B.J.move (v.f w)) (v.f w) (P₀ u) (z.V.kernel w) (z.V.exponent w)) := by
  let _ := fixedEigen_finite x.v.system x.v.orthogonal 3
  obtain ⟨l,hl,he⟩ := a.power
  have hβ : 3^(L.a*a.previous) = (3^L.a)^a.previous := pow_mul (3:ℕ) _ _
  have hd : 3 ≤ a.B.d := by linarith only [a.B.height,Nat.cast_nonneg (α := ℝ) M]
  exact Orbit.along_protected L x.s x.W a.B.t hS hp hQ x.smooth hs x.cubic a.positive
    hβ hl he ω.small x.first a.B.J z.V dc₀ a.R.positive a.width hw rfl
    a.R.gap hd x.gap a.R.step t.generates t.analytic v.printed v.finite hphys π hπ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
