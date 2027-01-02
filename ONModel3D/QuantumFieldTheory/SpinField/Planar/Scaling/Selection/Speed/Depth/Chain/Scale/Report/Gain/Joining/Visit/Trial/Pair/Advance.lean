module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Twinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Second

/-! Fund the plane comparison on the first trial as well as the second. Both quoted widths are fixed before their respective costs are installed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector)
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit (weakQuote outerProtection preWeak)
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
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "trial" => MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A
local notation "base₀" => BaseTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ A

local notation "quote₀" => Seed.Cap.Occupied.Quote.issue sp₀ (Seed.Cap.Occupied.Quote.basic sp₀)

open Seed.Cap.Occupied.Quote (dual basic Demand)
local notation "weak₀" => weakQuote ω.outer σ quote₀

theorem BaseTrial.advanced (b : base₀)
    (hb : ∀ᶠ i in atTop, b.Permits hθ i ∧
      ∀ x : trial i, x.toBaseTrial = b → x.Twin) (hg : b.generates) (P₀ : Demand sp₀) :
    ∃ k₀, ∃ x₀ : trial k₀, x₀.toBaseTrial = b ∧ x₀.Twin ∧
      ∃ a₀ : x₀.Paired (dual sp₀ P₀ weak₀) 1026,
        a₀.R.μ.val = preWeak a₀.pair.t.frame (a₀.pair.bid quote₀).width ω.outer σ ∧
        ∃ r₀ : a₀.Authority,
          P₀ a₀.pair.t a₀.B.d a₀.B.u (outerProtection L.A (L.a*a₀.previous)) ≤ r₀.m.cost ∧
      ∀ P P' : Demand sp₀, ∀ j₀ : ℕ, ∃ k, ∃ j : MeasuredTrial.Repeat x₀ k, j.next.Twin ∧
        ∃ a : j.next.Paired
          (dual sp₀ (fun t d u U => max (P t d u U) (P' t d u U)) weak₀) 1026,
          a.previous = k₀ ∧ j₀ ≤ a.B.j ∧
          a.R.μ.val = preWeak a.pair.t.frame (a.pair.bid quote₀).width ω.outer σ ∧
          ∃ r : a.Authority,
            P a.pair.t a.B.d a.B.u (outerProtection L.A (L.a*a.previous)) ≤ r.m.cost ∧
            P' a.pair.t a.B.d a.B.u (outerProtection L.A (L.a*a.previous)) ≤ r.m.cost := by
  obtain ⟨k₀,x₀,hx,ht,a₀,hμ₀⟩ := b.reserved hb hg (dual sp₀ P₀ weak₀) 1026 (by decide)
  obtain ⟨r₀,hprice⟩ := MeasuredTrial.Paired.authorize_at P₀ a₀ hμ₀
  subst b
  refine ⟨k₀,x₀,rfl,ht,a₀,hμ₀,r₀,hprice,?_⟩
  intro P P' j₀
  obtain ⟨k,j,hj,a,ha,hl,he,r,hpaid⟩ :=
    ht.register_again hb hg a₀ (fun t d u U => max (P t d u U) (P' t d u U)) j₀
  exact ⟨k,j,hj,a,ha,hl,he,r,max_le_iff.mp hpaid⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
