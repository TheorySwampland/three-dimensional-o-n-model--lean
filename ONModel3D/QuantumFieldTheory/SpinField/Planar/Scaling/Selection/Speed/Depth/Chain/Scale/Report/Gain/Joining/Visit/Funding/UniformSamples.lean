module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.FinerAlong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.PricedNear

/-! Record both measurements with the previously chosen uniform prices at every direction of the same lift. -/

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
    {ξ : Wide} {hξ : ξ.val < ω.outer.val}
    (f : Finer a z ξ hξ) {ι' : Type} [Fintype ι']

local notation "dc₀" => x.s.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "φ₀" => fun y : Modes x.v => fun i => t.b i (dc₀ y)
local notation "X₁" => a.pair.X.atWidth ξ (hξ.le.trans ω.small)

open Network.Flow
open Equator.Rigid (normalizedKernel)
open scoped Ring
local notation "G₀" => a.pair.t.gain
local notation "C₁" => (2 + max 1 ‖a.pair.t.gain.sheet‖)
local notation "A₁" => (1 + ‖(LinearMap.toContinuousLinearMap
  (Mark.gram a.pair.t.frame (Grade.law (normalizedKernel Q) Δ₀)))⁻¹ʳ‖)

include f in
set_option maxHeartbeats 5500000 in
theorem Finer.uniform_samples (u : Motion a z) (h₀ : 0 < ξ.val)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (r : z.Report) (π : (ι' → ℝ) → Modes x.v) (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0) :
    ∀ᶠ b : ℝ in 𝓝 0, ∀ i : Experiment.Direction (φ₀) π,
      let w := dc₀ (π (b • i.val))
      let y := a.B.J.move (u.f w)
      ∃ p₁ : Grade.Raw G₀ a.pair.t.book ξ C₁ A₁ Δ₀,
        ∃ T : Calibration.High.Interpret.Stamp a.R.supply.h a.R.supply.m.a a.R.supply.o y,
          p₁.K = z.V.kernel w ∧ p₁.δ = z.V.exponent w ∧
          T.b = a.pair.t.book ∧ T.L = p₁.L ∧ T.D = p₁.D ∧
          a.R.supply.Observed a.R.gap a.R.k y T := by
  let _ := fixedEigen_finite x.v.system x.v.orthogonal 3
  have hbase : a.pair.J.move (f.f 0) = (X₁).base :=
    (f.arc (fun _ => 0) rfl analyticAt_const).2.2.1
  have hb := Orbit.priced_near a.pair.t a.pair.J z.V (hξ.le.trans ω.small)
    f.base f.analytic hbase
  have hd : Tendsto (dc₀) (𝓝[{y | (φ₀) y = 0}] (0:Modes x.v)) (𝓝 0) := by
    simpa only [map_zero] using ((dc₀).continuous.tendsto (0:Modes x.v)).mono_left
      (show 𝓝[{y | (φ₀) y = 0}] (0:Modes x.v) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have he := Experiment.Direction.near (φ := φ₀)
    (fun i => (t.analytic i).comp_of_eq ((dc₀).analyticAt _) (map_zero _)) hπ hz
    (hd.eventually hb)
  filter_upwards [he,f.along h₀ hs r π hπ hz,u.along hs r π hπ hz] with b hb hf hu i
  obtain ⟨w⟩ := hf i
  obtain ⟨v⟩ := hu i
  obtain ⟨p₁,hK,hδ⟩ := hb i ⟨w.token⟩
  obtain ⟨hL,hD⟩ := v.token.agree_weak p₁ a.pair.ends.symm hK hδ
  exact ⟨p₁,v.token.stamp,hK,hδ,v.token.book.trans a.pair.book,hL,hD,v.observed⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
