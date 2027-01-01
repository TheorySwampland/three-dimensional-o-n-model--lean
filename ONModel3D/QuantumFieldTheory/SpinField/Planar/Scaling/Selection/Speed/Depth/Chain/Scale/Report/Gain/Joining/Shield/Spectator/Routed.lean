module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.End.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Spatial.Select

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! Produce both the actual short reading and the universal generator before choosing a multiple of the first period. -/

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


theorem RoutedTrial.of_priced {η' σ : ℝ} {ω : CutWidths L.a σ} {θ₁ : Wide}
    (hl : L.Projected) (hm : ω.outer.val < θ₁.val) (hh : θ₁.val ≤ 1/10)
    (hω : loss L.first.frame θ₁.val ≤ σ)
    (hs : Network.Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (ht : RoutedTrial hν hS hp hQ hw ε' η' L.a σ)
    (hi : RenewalPriced (hS := hS) (hp := hp) (hw := hw) (hQ := hQ) L ε' η' σ ω) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  obtain ⟨η,hη,hσ,hspec,hgap,c,ψ,hψ,hc,hψ',e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hfreq,
    he,hε,had,_,_,_,_,_,ha,hR,hstart,hT,θ,hθ,δ,hδ,κ₀,hκ,U,hU,hV,τ₀,hτ₀,γ₀,hγ₀,hpacket⟩ := ht
  let top : TopologicalSpace (A × Tag.Bits) := ⊥
  have disc : DiscreteTopology (A × Tag.Bits) := ⟨rfl⟩
  have bor : BorelSpace (A × Tag.Bits) := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  obtain ⟨τ,hτ,α,hα,γ,hγ,hreq⟩ := hi η hη hσ hspec hgap c ψ hψ hc hψ'
    e ξ q r A fa ma sa na top disc bor f R ε d h ρ hξ hfreq he hε had ha hR hstart hT
    θ hθ δ hδ κ₀ hκ U hU hV τ₀ hτ₀ γ₀ hγ₀
  obtain ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,haux,S₀,hfirst⟩ :=
    hpacket τ hτ α hα γ hγ
  have hchoose := hreq hsep t ht n g hg hg' D B H χ hD htr S₀
  obtain ⟨_,hsmall,hfull⟩ := Radial.Magnetic.Spin.measured hν hS hp hw hQ
  have hdim : dimension p Q < 1 := hsmall.trans (by norm_num)
  let _ := (Spectrum.measured hν hS hp hw hQ).system.finite 3
  have hx := reads_at_multiples L hσ hspec hgap hfull S₀ hR hstart hU hV
    haux hl hm hh hω hS hp hQ hdim hT
  have hgen : Generates Q (dimension p Q) σ (Spectrum.measured hν hS hp hw hQ) S₀ ρ
      (rebase Q c (reader h ψ ξ)) (sub_pos.mpr (hU.small.trans_lt (half_lt_self hstart)))
      (Evidence hν hS p Q (dimension p Q) c h hψ.interior ρ ξ θ δ τ α γ t g D η σ) :=
    Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable.Spatial.generate
      (Spectrum.measured hν hS hp hw hQ) hσ hspec hgap hfull S₀ hR hstart hU hV haux
  obtain ⟨k,hresult,hx',hk,hwidth,hprep,hest,hcell,v,z,hv,hp₀,W,hsm,hver,hcu,hseed,
    _,r',hr⟩ := (hchoose.and_eventually (hx.and hfirst)).exists
  have hread := hx' v z hv hp₀ W hseed hcu
  have hwin := hresult hk hwidth hprep hest hcell v z hv hp₀ W hsm hver hcu hseed hread hgen r' hr
  exact L.of_windows z W ω r' hS hp hw hQ hdim hsm hs hcu hk hwidth hread hc
    hprep.1 hD hv had hr hwin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
