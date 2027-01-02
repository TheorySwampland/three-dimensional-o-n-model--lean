module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Along

/-! Select the second stationary experiment on a multiple of the first period. Its coordinates are built with the first orthonormal basis, so both physical charts can be read on the same field. -/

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
    {A₀ : ℝ}


open Chain.Scale.Cap.Physical (Design)
open Selection.Letter.Period.Magnetic.Short.Free (Fields)

structure Repeat (x₀ : trial k₀) (k : ℕ) where
  permit : x₀.toBaseTrial.Permits hθ k
  v : Model Q Δ₀ (tri (L.a*k)) (A × Tag.Bits)
  s : Stationary v
  witness : Lookup.Witness hν S p x₀.c x₀.h x₀.ψ x₀.ξ x₀.τ x₀.g x₀.t x₀.D x₀.ρ v
  positive : 0 < entry v.system v.W 0 0
  design : Design v x₀.s.setup.orthonormalBasis
  W : Fields design.coordinates (Δ₀+2*σ)
  verified : Radial.Magnetic.Word.Survey.Verified v
  cubic : W.seed.Cubic
  seed : W.seed = Radial.Magnetic.Word.Seed.physical v witness.action positive
  power : ∃ l > (0:ℕ), width (tri (L.a*k)) = (3^(L.a*k₀))^l

namespace Repeat

variable {x₀ : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k₀} (j : Repeat x₀ k)

abbrev next : trial k := j.permit.select j.v (j.design.packet j.s.inner j.s.outer)
  j.witness j.positive j.W j.design.available j.verified j.cubic j.seed

theorem basis : j.next.s.setup.orthonormalBasis = x₀.s.setup.orthonormalBasis :=
  j.design.chosen

theorem base : j.next.toBaseTrial = x₀.toBaseTrial := rfl

include j in
theorem multiple (a₀ : Paired x₀ q M) :
    ∃ l > (0:ℕ), width (tri (L.a*k)) = (3^(L.a*a₀.previous))^l := by
  obtain ⟨l,hl,he⟩ := j.power
  obtain ⟨b,hb,hv⟩ := a₀.power
  refine ⟨b*l,mul_pos hb hl,?_⟩
  rw [he,pow_mul _ b l,← hv,width_tri]

end Repeat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
