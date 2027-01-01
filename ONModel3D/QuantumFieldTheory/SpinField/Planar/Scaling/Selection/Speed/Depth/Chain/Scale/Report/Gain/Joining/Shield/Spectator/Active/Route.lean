module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Routed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Assemble
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! On a single physical height trial take a sufficiently late multiple and assemble its verified stationary witness. The initial height remains available to the renewal estimate at the chosen amplitude. -/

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
    (L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀)


open Chain.Scale.Cap.Physical (CutWidths)
variable [Nonempty κ]


open Chain.Scale.Report.Gain.Carrier.Spin.Run (comparisons_of_measured)
open Chain.Scale.Report.Gain.Ladder (tri_top)

theorem signed_route {η' : ℝ} (hε' : 0 < ε') (hη' : 0 < η')
    (hl : L.Projected)
    (hs : Network.Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ (ω : CutWidths L.a σ) (θ₁ : Wide),
      ω.outer.val < θ₁.val → θ₁.val ≤ 1/10 → loss L.first.frame θ₁.val ≤ σ →
      RenewalSigned (hS := hS) (hp := hp) (hw := hw) (hQ := hQ) L ε' η' σ ω →
      HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  obtain ⟨b,hb,a,ha₀,hcmp⟩ := comparisons_of_measured hν hS hp hw hQ
  obtain ⟨d₁,hd₁,htraced⟩ := Radial.Magnetic.Actual.Bridge.traced_threshold hν
  let η := min (min η' b) d₁
  let ε₀ := min (min ε' a) η
  have hη : η ∈ Set.Ioc (0:ℝ) η' :=
    ⟨lt_min (lt_min hη' hb) hd₁,(min_le_left _ _).trans (min_le_left _ _)⟩
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε' ha₀.1) hη.1
  have hηd : η ≤ d₁ := min_le_right _ _
  have hηb : η ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  filter_upwards [signed_height_trial hν hS hp hQ hw hε₀ hη.1] with σ ht ω θ₁ hm hh hω hi
  obtain ⟨hσ,hspec,hgap,c,ψ,hψ,hc,hψ',e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hfreq,
    he₀,ha,hR,hstart,hT,θ,hθ,δ,hδ,κ₀,hκ,U,hU,hV,τ₀,hτ₀,hactive,γ₀,hγ₀,hpacket⟩ := ht
  have hε : ε ≤ η := he₀.2.trans (min_le_right _ _)
  have he : ε ∈ Set.Ioc (0:ℝ) ε' :=
    ⟨he₀.1,he₀.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hea : ε ≤ a := he₀.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have had := htraced (hε.trans hηd) hηd
  let top : TopologicalSpace (A × Tag.Bits) := ⊥
  have disc : DiscreteTopology (A × Tag.Bits) := ⟨rfl⟩
  have bor : BorelSpace (A × Tag.Bits) := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  obtain ⟨τ,hτ,α,hα,γ,hγ,hreq⟩ := hi η hη hσ hspec hgap c ψ hψ hc hψ'
    e ξ q r A fa ma sa na top disc bor f R ε d h ρ hξ hfreq he hε had ha hR hstart hT
    θ hθ δ hδ κ₀ hκ U hU hV τ₀ hτ₀ γ₀ hγ₀ hactive
  obtain ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,haux,S₀,_⟩ :=
    hpacket τ hτ α hα.1 γ hγ
  have hchoose := hreq hsep t ht n g hg hg' D B H χ hD htr S₀
  obtain ⟨_,hsmall,hfull⟩ := Radial.Magnetic.Spin.measured hν hS hp hw hQ
  have hdim : dimension p Q < 1 := hsmall.trans (by norm_num)
  let _ := (Spectrum.measured hν hS hp hw hQ).system.finite 3
  have htail := haux.mono fun _ hj => And.intro hj.1.1 hj.2
  have hx := reads_at_multiples L hσ hspec hgap hfull S₀ hR hstart hU hV
    htail hl hm hh hω hS hp hQ hdim hT
  have hgen : Generates Q (dimension p Q) σ (Spectrum.measured hν hS hp hw hQ) S₀ ρ
      (rebase Q c (reader h ψ ξ)) (sub_pos.mpr (hU.small.trans_lt (half_lt_self hstart)))
      (Evidence hν hS p Q (dimension p Q) c h hψ.interior ρ ξ θ δ τ α γ t g D η σ) :=
    Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable.Spatial.generate
      (Spectrum.measured hν hS hp hw hQ) hσ hspec hgap hfull S₀ hR hstart hU hV htail
  have hu : Tendsto (fun k : ℕ => L.a*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k L.depth) tendsto_id
  obtain ⟨k,hresult,hx',hk,haux',hcmp'⟩ := (hchoose.and_eventually
    (hx.and ((eventually_gt_atTop 0).and
      ((hu.eventually haux).and (hu.eventually (tri_top.eventually hcmp)))))).exists
  have hwidth : width (tri (L.a*k)) = (3^L.a)^k := (width_tri _).trans (pow_mul _ _ _)
  have hprep := haux'.1.1
  have hvalid := haux'.1.2
  have hest := haux'.2.1
  have hcell := haux'.2.2
  obtain ⟨v,z,hv,hp₀,W,hsm,hver,hcu,hseed⟩ := hprep.2.2.2.2.2
  obtain ⟨r',hr⟩ := Chain.Scale.Report.Gain.Joining.Experiment.assembled hcmp' hp hQ hη.1
    hε hηb hea hα.2 hprep.1 hprep.2.1 ha hψ' hg hD hc v hv z.outer z.setup z.coordinates
  have hread := hx' v z hv hp₀ W hseed hcu
  have hwin := hresult hk hwidth hprep hvalid hest hcell v z hv hp₀ W hsm hver hcu hseed hread hgen r' hr
  exact L.of_windows z W ω r' hS hp hw hQ hdim hsm hs hcu hk hwidth hread hc
    hprep.1 hD hv had hr hwin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
