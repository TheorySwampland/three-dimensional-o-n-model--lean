module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Realized
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! Evaluate the old observation, with all rows and both windows, under the local realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record

open Critical Filter MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Joining
open Equator.Law (dimension)
open Network
open Network.Flow (Spectrum Wide)
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout Modes)
open Radial.Magnetic.Word
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}

open Chain.Scale.Cap.Physical (CutWidths)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]
    {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {a : x.Session} {t : a.Record}
    {z : t.Sheet} (q : z.Report)
    [FiniteDimensional ℝ (Modes x.v)] (p₀ : t.Price)

attribute [local instance] Chain.Scale.Cap.Physical.Template.book_finite

local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "start₀" => Real.log (width 1)
local notation "ℓ₀" => Real.log (width (tri (L.a*k)))
local notation "e₀" => x.s.setup.orthonormalBasis.toBasis.equivFunL

set_option maxHeartbeats 5200000 in
theorem Sheet.Report.observation_local (hspan : 64 ≤ L.R.val*L.A) (h : q.LocalRealized) :
    Nonempty (q.Observation p₀) := by
  obtain ⟨U,_,_,_,_,J,b,G,u,s,ht,hca,o,r,hr,η,hη,ρ,hρ,ha,hf⟩ := h
  have hl := a.live
  have hc := a.countable
  have hG : 0 < p₀.G := (by decide : 0 < (8:ℕ)).trans_le (p₀.geometry 1 le_rfl).index
  obtain ⟨⟨reading,hn⟩,hfixed,hrestore⟩ :=
    Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.calibrated_local (I' := a.J') (G := a.G) (β := a.β) (s₀ := start₀)
      (ℓ := ℓ₀) (F₀ := t.T.frame) (b := t.T.book) (k := z.V.kernel ∘ e₀)
      a.C a.nested.wide hp hQ x.visits x.evidence x.valid x.active
      x.witness x.cell x.probe sp₀ q.Φ q.initial t.registered q.columns a.cost_pos
      rfl a.envelope a.range a.power x.entry_pos t.T.period (p₀.geometry 1 le_rfl).short
      p₀.margin.positive.le hG p₀.order q.physical q.amplitude
      ⟨r,hr,η,hη,ρ,hρ,ha,1,zero_le_one,hf.mono fun _ hi => hi.2⟩
      (hf.mono fun _ hi => hi.1) ht hca
  have hmass : 2 ≤ L.R.val*L.A := (by norm_num : (2:ℝ) ≤ 64).trans hspan
  obtain ⟨hs,β,h₁,h₂,z',K,hK,outer,inner,hco,hreg,hbase,E₀,hstage⟩ :=
    Coupling.panel (k := z.V.kernel ∘ e₀) (δ₂ := z.V.exponent ∘ e₀)
      t.T reading ω a.nested a.C.positive x.evidence.1.joint.rule x.witness x.entry_pos
      x.adapted x.invariant x.correct a.accepted hp hw x.errors a.power a.envelope a.bound
      t.wall hmass p₀.small p₀.height p₀.tree p₀.geometry p₀.order p₀.cost p₀.price.le
      hn x.verified x.W x.seed x.positive t.right t.printed t.regular t.base t.ideal
      t.observed t.records hfixed hrestore q.points
  exact ⟨⟨reading,hn,hs,β,h₁,h₂,z',K,hK,outer,inner,hco,hreg,hbase,E₀,hstage⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
