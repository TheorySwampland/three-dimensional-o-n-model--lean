module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Deferred
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.External
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Certificate

/-! Fix the first column and its physical certificate before selecting a cost for the second trial. The plane quotation covers both models, and the square estimate uses the earlier finite words at the actual rate. -/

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

open Shield.Frontier.Letter
open Recovery.Letter
open Radial.Magnetic.Word.Restore.Product (earlierRate)
open MeasuredTrial (Ledger)

theorem BaseTrial.priced_pair (b : base₀)
    (hb : ∀ᶠ i in atTop, b.Permits hθ i ∧
      ∀ x : trial i, x.toBaseTrial = b → x.Twin) (hg : b.generates) (P₀ : Demand sp₀) :
    ∃ k₀, ∃ x₀ : trial k₀, x₀.toBaseTrial = b ∧ x₀.Twin ∧
      ∃ a₀ : x₀.Paired (dual sp₀ P₀ weak₀) 1026,
        a₀.R.μ.val = preWeak a₀.pair.t.frame (a₀.pair.bid quote₀).width ω.outer σ ∧
      a₀.pair.t.External hν S p ∧ ∃ r₀ : a₀.Authority,
        P₀ a₀.pair.t a₀.B.d a₀.B.u (outerProtection L.A (L.a*a₀.previous)) ≤ r₀.m.cost ∧
      ∃ c₀ : a₀.Column, ∃ c₁ > (0:ℝ), ∃ D H q, ∃ m : Network.Mobius.Table.Mesh ν S p Q 1,
        Shield.Spectator.Free.Certificate hν m a₀.B.X D H q c₁ ∧ a₀.Priced c₁ ∧
      ∀ (G : Demand sp₀) (C₀ : ℝ) (K₀ : ℕ) (j₀ : ℝ → ℕ)
        (P : ∀ {α : ℝ}, x₀.Ledger a₀.R.H (Pairing.exponent a₀.B.X.F a₀.R.μ c₁) 1 c₀.fee C₀ α K₀ a₀.R.θ
            a₀.R.v a₀.R.μ.val (Network.Flow.gapRate a₀.B.X.F.ratio.val)
            ((Fintype.card (A × Tag.Bits):ℝ) * (a₀.Z.T+1))
            → 0 < α → α ≤ 1 → Demand sp₀),
      ∃ k, ∃ j : MeasuredTrial.Repeat x₀ k, j.next.Twin ∧
      ∃ P₁ : Demand sp₀, ∃ a : j.next.Paired (dual sp₀ P₁ weak₀) 1026,
        a.previous = k₀ ∧ j₀ a.B.d ≤ a.B.j ∧
        a.R.μ.val = preWeak a.pair.t.frame (a.pair.bid quote₀).width ω.outer σ ∧
      a.pair.t.External hν S p ∧ ∃ r : a.Authority,
        let U := outerProtection L.A (L.a*a.previous)
        let α := earlierRate |G a.pair.t a.B.d a.B.u U| a.R.μ.val a.pair.t.frame.ratio.val
        P₀ a.pair.t a.B.d a.B.u U ≤ r.m.cost ∧
        ∃ hα : 0 < α, ∃ hα' : α ≤ 1,
        ∃ v : x₀.Ledger a₀.R.H (Pairing.exponent a₀.B.X.F a₀.R.μ c₁) 1 c₀.fee C₀ α K₀ a₀.R.θ
            a₀.R.v a₀.R.μ.val (Network.Flow.gapRate a₀.B.X.F.ratio.val)
            ((Fintype.card (A × Tag.Bits):ℝ) * (a₀.Z.T+1)),
          P v hα hα' a.pair.t a.B.d a.B.u U * v.square.price ≤ r.m.cost := by
  obtain ⟨k₀,x₀,hx,ht,a₀,hμ₀,he₀,r₀,hprice,h⟩ := b.deferred hb hg P₀
  obtain ⟨c₀⟩ := a₀.supply
  obtain ⟨c,hc,D,H,q,m,hr⟩ := a₀.B.prepared.certificate hS hp hQ
  obtain ⟨c₁,hc₁,hcert,hweak⟩ := a₀.with_external hc he₀ hr
  refine ⟨k₀,x₀,hx,ht,a₀,hμ₀,he₀,r₀,hprice,c₀,c₁,hc₁,D,H,q,m,hcert,hweak,?_⟩
  intro G C₀ K₀ j₀ P
  let u := MeasuredTrial.Paired.ledger c₀ a₀.R.θ hc₁ zero_lt_one C₀ K₀
  obtain ⟨k,j,hj,a,ha,hl,hμ,he,r,hplane,hpaid⟩ := h P₀ (Ledger.reserve ω G u P) j₀
  let P₁ : Demand sp₀ := fun t d u' U => max (P₀ t d u' U) (Ledger.reserve ω G u P t d u' U)
  exact ⟨k,j,hj,P₁,a,ha,hl,hμ,he,r,hplane,Ledger.selected G u P a r hμ hpaid⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
