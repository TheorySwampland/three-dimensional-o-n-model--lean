module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Package
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Period

/-! The protected schedule and the low price use the same measured trial, with a common basis, period and book. -/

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
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Anchored FieldFamily field_family)
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
  (Pairing Quote Display Register Block outerProtection)
open scoped Classical Topology

set_option maxHeartbeats 3800000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000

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
structure Paired (x : trial k) (q : Quote sp₀) (M : ℕ) where
  large : 1025 ≤ M
  previous : ℕ
  positive : 0 < previous
  separated : 131072 * L.A ≤ ((3^(L.a*previous):ℕ):ℝ)
  C₀ : ℝ
  B : Display hν S p sp₀ x.s.setup.orthonormalBasis M (L.a*previous) (outerProtection L.A (L.a*previous))
    (outerProtection L.A (L.a*previous)) C₀
  pair : Pairing B L.A
  quoted : C₀ = (pair.bid q).cost
  inner : x.support.inner < B.u
  outer : x.support.outer < B.u
  late : M ≤ B.j
  fields : FieldFamily B.t B.J x.W
  weak : FieldFamily pair.t pair.J x.W
  R : Register (A := A) B (rebase Q x.c (reader x.h x.ψ x.ξ)) σ x.support.inner x.support.outer
  Z : Block R (tri (L.a*k))
  narrow : R.θ.val < ω.outer.val
  paid : R.θ.val < (pair.bid q).width.val
  horizon : M ≤ R.ℓ
  high : 1 ≤ R.H
  first : M ≤ Z.a
  last : M ≤ Z.n
  power : ∃ l > (0:ℕ), width (tri (L.a*k)) = (3^(L.a*previous))^l
  armed : Z.armed x.ρ x.margin_pos x.v.interior

theorem Paired.cost {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote sp₀} (a : Paired x q M) : (a.pair.bid q).cost ≤ a.B.X.F.cost := a.pair.quoted q a.quoted

theorem Paired.period {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote sp₀} (a : Paired x q M) : a.B.X.F.period = (((3^L.a)^a.previous:ℕ):ℝ) := by
  rw [a.B.ternary,pow_mul]

theorem Paired.width {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote sp₀} (a : Paired x q M) : a.R.μ.val < ω.outer.val := a.R.less.trans a.narrow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
