module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Record

/-! Preserve the dimension-dependent length requirement when carrying a later trial across the chosen basis. -/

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
  (preWidth preWeak Pairing Quote Display Register Block outerProtection)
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
theorem attach_after (x : trial k) (q : Quote sp₀) (hM : 1025 ≤ M) (hk₀ : 0 < k₀)
    {y : OrthonormalBasis (Fin x.s.rank) ℝ (fixedEigen (sp₀).system (sp₀).orthogonal 3)}
    (hy : x.s.setup.orthonormalBasis = y)
    (B : Display hν S p sp₀ y M (L.a*k₀) (outerProtection L.A (L.a*k₀))
      (outerProtection L.A (L.a*k₀)) C₀) (pair : Pairing B L.A)
    (hlargest : 131072 * L.A ≤ ((3^(L.a*k₀):ℕ):ℝ))
    (hc : C₀ = (pair.bid q).cost)
    (hi : x.support.inner < B.u) (ho : x.support.outer < B.u) (hj : M ≤ B.j) {j₀ : ℝ → ℕ}
    (hj₀ : j₀ B.d ≤ B.j) (hExternal : pair.t.External hν S p)
    (hf : FieldFamily B.t B.J x.W)
    (R : Register B (rebase Q x.c (reader x.h x.ψ x.ξ)) σ x.support.inner x.support.outer)
    (Z : Block R (tri (L.a*k)))
    (hn : R.θ.val < ω.outer.val) (hb : R.θ.val < (pair.bid q).width.val)
    (hL : M ≤ R.ℓ) (hH : 1 ≤ R.H) (ha : M ≤ Z.a) (hd : M ≤ Z.n)
    (hpw : ∃ l > (0:ℕ), width (tri (L.a*k)) = (3^(L.a*k₀))^l)
    (hm : R.μ.val = preWeak pair.t.frame (pair.bid q).width ω.outer σ)
    (hz : Z.armed x.ρ x.margin_pos x.v.interior) :
    ∃ a : x.Paired q M, a.R.μ.val = preWeak a.pair.t.frame (a.pair.bid q).width ω.outer σ ∧
      a.previous = k₀ ∧ j₀ a.B.d ≤ a.B.j ∧ a.pair.t.External hν S p := by
  subst y
  exact ⟨⟨hM,k₀,hk₀,hlargest,C₀,B,pair,hc,hi,ho,hj,hf,field_family pair.t pair.J x.W,
    R,Z,hn,hb,hL,hH,ha,hd,hpw,hz⟩,hm,rfl,hj₀,hExternal⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
