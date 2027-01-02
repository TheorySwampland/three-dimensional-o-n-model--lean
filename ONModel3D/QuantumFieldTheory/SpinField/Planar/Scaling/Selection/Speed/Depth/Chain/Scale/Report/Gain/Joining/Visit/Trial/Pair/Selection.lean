module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Generated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Tail
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! Select the repeated low charts and the common weak and strong high templates at one frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Period.Magnetic (Trigonometric)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (of_measured)
open Selection.Letter.Packet.Sensor (step)
open Chain.Scale.Report.Gain.Ladder (tri Runs Selected)
open Chain.Scale.Report.Gain.Carrier.Common (HarmonicStart)
open UniqueCFT.Report (Law)

open Chain.Scale.Cap.Physical (Stationary stationary_packet tolerance)
open Chain.Scale.Report.Gain.Joining.Packet (Valid)
open Selection.Return.Local.Smooth (Available)
open scoped Topology
open Equator.Law (dimension)
open Selection.Letter.Period.Magnetic.Short.Free (Fields physical_fields)
open Network.Eliminate (low)
open Chain.Scale.Report.Gain.Ladder (width_tri)
open Selection.Letter.Packet.Field (Model)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {η ε' : ℝ}

open Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Support)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (First Provides)
open Network.Flow (Spectrum)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Aligned Comparisons)
open Radial.Magnetic.Actual.Bridge (TracedAdmits)
open scoped Classical

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

open Chain.Scale.Cap.Physical (Layout CanChoose)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (ReadsFirst reads_at_multiples)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable.Spatial (Generates)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector sector_finite)
open Selection.Letter.Period.Magnetic.Placement (loss)
open Network.Flow (Wide)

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
variable [Nonempty κ]

open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable
open Chain.Scale.Cap.Physical (Tolerances)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

local notation "Δ₀" => dimension p Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ

open Chain.Scale.Report.Gain.Carrier.Spin.Run (comparisons_of_measured)
open Chain.Scale.Report.Gain.Ladder (tri_top)

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

def DualTrials (L : Layout hν S p sp₀ E q₀)
    (ω : CutWidths L.a σ) (θ₁ : Wide) (hθ : θ₁.val ≤ 1/10) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (_ : MeasurableSpace A) (_ : BorelSpace A) (_ : Nonempty A) (b : BaseTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ A),
    b.generates ∧ ∀ᶠ k in atTop, b.Permits hθ k ∧
      ∀ x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k,
        x.toBaseTrial = b → x.Twin

omit [Nonempty κ] in
theorem dual_trials {η' : ℝ} (hε' : 0 < ε') (hη' : 0 < η')
    (htol : ∀ {ε η : ℝ}, ε ≤ ε' → ε ≤ η → η ≤ η' → Tolerances hν hS hp hw ε η)
    (hl : L.Projected) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ (ω : CutWidths L.a σ) (θ₁ : Wide),
      ω.outer.val < θ₁.val → ∀ hθ : θ₁.val ≤ 1/10, loss L.first.frame θ₁.val ≤ σ →
      DualTrials (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ := by
  obtain ⟨b,hb,a,ha₀,hcmp⟩ := comparisons_of_measured hν hS hp hw hQ
  obtain ⟨d₁,hd₁,htraced⟩ := Radial.Magnetic.Actual.Bridge.traced_threshold hν
  let η := min (min η' b) d₁
  let ε₀ := min (min ε' a) η
  have hη : η ∈ Set.Ioc (0:ℝ) η' :=
    ⟨lt_min (lt_min hη' hb) hd₁,(min_le_left _ _).trans (min_le_left _ _)⟩
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε' ha₀.1) hη.1
  have hηd : η ≤ d₁ := min_le_right _ _
  have hηb : η ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  filter_upwards [signed_height_trial hν hS hp hQ hw hε₀ hη.1] with σ ht ω θ₁ hm hh hω
  obtain ⟨hσ,hspec,hgap,c,ψ,hψ,hc,hψ',e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hfreq,
    he₀,ha,hR,hstart,hT,θ,hθ,δ,hδ,κ₀,hκ,U,hU,hV,τ₀,hτ₀,hactive,γ₀,hγ₀,hpacket⟩ := ht
  have hε : ε ≤ η := he₀.2.trans (min_le_right _ _)
  have he : ε ∈ Set.Ioc (0:ℝ) ε' :=
    ⟨he₀.1,he₀.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hea : ε ≤ a := he₀.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have had := htraced (hε.trans hηd) hηd
  let top : TopologicalSpace A := ⊥
  have disc : DiscreteTopology A := ⟨rfl⟩
  have bor : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  obtain ⟨τ₁,hτ₁,hcorrect⟩ := hfreq
  let τ := min τ₀ τ₁
  have ht₀ : τ ≤ τ₀ := min_le_left _ _
  have hτ : 0 < τ := lt_min hτ₀.1 hτ₁
  have hhalf : (1/2 : ℝ) ∈ Set.Ioc (0:ℝ) (1/2) := ⟨by norm_num, le_rfl⟩
  obtain ⟨_,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,haux,S₀,_⟩ :=
    hpacket τ ⟨hτ,ht₀⟩ (1/2) hhalf.1 γ₀ ⟨hγ₀.1,le_rfl⟩
  have herr := htol he.2 hε hη.2
  let trial : BaseTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ A := {
    positive := hσ
    gap := hspec
    band := hgap
    wider := hm
    cost := hω
    c := c
    ψ := ψ
    probe := hψ
    visits := hc
    invariant := hψ'
    e := e
    ξ := ξ
    signal := hξ
    q := q
    r := r
    f := f
    R := R
    ε := ε
    d := d
    h := h
    ρ := ρ
    adapted := ha
    harmonic := hR
    cell := hT
    η := η
    errors := herr
    budget := hε
    positive_error := he.1
    trace := had
    θ := θ
    δ := δ
    τ := τ
    α := 1/2
    γ := γ₀
    tolerance := hτ
    bound := ht₀.trans hτ₀.2
    depth := hhalf
    bend := hγ₀
    correct := hcorrect.mono ((min_le_left _ _).trans (min_le_right _ _))
    active := hactive.mono ht₀
    t := t
    time := ht
    n := n
    g := g
    arranged := hg
    outside := hg'
    D := D
    fourier := htr
    support := S₀
    approximate := ⟨B,H,χ,hD⟩
    start := start (of_measured hν hS hp hw hQ) c ψ e ξ
    start_pos := hstart
    margin := _
    margin_pos := sub_pos.mpr (hU.small.trans_lt (half_lt_self hstart)) }
  refine ⟨A,fa,top,disc,ma,bor,na,trial,?_,?_⟩
  · exact Spatial.certified_generate sp₀ hσ hspec hgap (Radial.Magnetic.Spin.measured hν hS hp hw hQ).2.2
      S₀ hR hstart hU hV (haux.mono fun _ hj => ⟨hj.1.1,hj.2⟩)
  obtain ⟨_,hsmall,hfull⟩ := Radial.Magnetic.Spin.measured hν hS hp hw hQ
  have hdim : dimension p Q < 1 := hsmall.trans (by norm_num)
  have htail := haux.mono fun _ hj => And.intro hj.1.1 hj.2
  have hx := reads_at_multiples L hσ hspec hgap hfull S₀ hR hstart hU hV
    htail hl hm hh hω hS hp hQ hdim hT
  have hu : Tendsto (fun k : ℕ => L.a*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k L.depth) tendsto_id
  have hslot := Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable.available
    (θ₀ := θ) (δ₀ := δ) (τ := τ) (α := 1/2) (γ := γ₀) (η₀ := η) (t := t)
    (hψ := hψ.interior) (hS := hS) L hσ hspec hgap hfull S₀ hR hstart hU hV hl hm hh hω
  filter_upwards [hx,hslot,eventually_gt_atTop 0,hu.eventually haux,
    hu.eventually (tri_top.eventually hcmp)] with k hx' hs hk haux' hcmp'
  refine ⟨?_,trial.twin (k := k) (hθ := hh) ?_⟩
  · refine ⟨hk,haux'.1.1,haux'.1.2,?_⟩
    intro v z hv hp₀ W hseed hcu
    have hread := hx' v z hv hp₀ W hseed hcu
    have hchoice := CertifiedChoice.select L z (hs haux) hv
    have hsecure := Spatial.secured_of_tail sp₀ hσ hspec hgap hfull S₀ hR hstart hU hV haux
      hp hw hQ rfl herr.design (Nat.mul_pos L.depth hk) z W
    exact ⟨hread,hchoice,hsecure,Chain.Scale.Report.Gain.Joining.Experiment.assembled hcmp'
      hp hQ hη.1 hε hηb hea hhalf.2 haux'.1.1.1 haux'.1.1.2.1 ha hψ' hg hD hc
      v hv z.outer z.setup z.coordinates⟩
  intro v z W
  exact Spatial.twin_of_tail sp₀ hσ hspec hgap hfull S₀ hR hstart hU hV haux
    hp hw hQ rfl herr.design (Nat.mul_pos L.depth hk) z W

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
