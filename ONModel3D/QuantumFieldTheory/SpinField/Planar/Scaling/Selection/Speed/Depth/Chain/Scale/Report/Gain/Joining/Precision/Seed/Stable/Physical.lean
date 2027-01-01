module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Generate

/-! Reduce the initial visit tolerance once, before any alphabet,
period or high-band cutoff has been chosen. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical Filter MeasureTheory NonGaussian
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {η ε' : ℝ}

set_option maxHeartbeats 1600000
set_option maxRecDepth 5120
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000


open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (Generates)

theorem stable_trial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hε : 0 < ε') (hη : 0 < η) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), StableTrial hν hS hp hQ hw ε' η σ := by
  obtain ⟨e₀,he₀,hchoose⟩ := Chain.Scale.Cap.Physical.choose_tolerance hν hS hp hw
  filter_upwards [Radial.Magnetic.Word.Magnet.physical_trial hν hS hp hQ hw (lt_min hε he₀) hη] with σ ht
  obtain ⟨hσ,hspec,hgap,c,ψ,hψ,hc,hi,e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hfreq,hε',ha,hR,
    hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,τ₀,hτ₀,γ₀,hγ₀,hpacket⟩ := ht
  refine ⟨hσ,hspec,hgap,c,ψ,hψ,hc,hi,e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,
    hξ,hfreq,⟨hε'.1,hε'.2.trans (min_le_left _ _)⟩,ha,hR,hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,
    τ₀,hτ₀,γ₀,hγ₀,?_⟩
  intro τ hτ α hα γ hγ
  obtain ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,haux,S₀,_⟩ :=
    hpacket τ hτ α hα γ hγ
  refine ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,haux,S₀,?_⟩
  have hfull := (Radial.Magnetic.Spin.measured hν hS hp hw hQ).2.2
  have hgen : Generates Q (dimension p Q) σ (Spectrum.measured hν hS hp hw hQ) S₀ ρ
      (Selection.Letter.Packet.Field.rebase Q c (Meet.Restart.Tagged.reader h ψ ξ))
      (sub_pos.mpr (hU.small.trans_lt (half_lt_self hs)))
      (Evidence hν hS p Q (dimension p Q) c h hψ.interior ρ ξ θ δ τ α γ t g D η σ) :=
    Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable.generate
      (Spectrum.measured hν hS hp hw hQ) hσ hspec hgap hfull S₀ hR hs hU hV haux
  filter_upwards [eventually_gt_atTop 0,haux] with w hw₀ hw'
  exact ⟨hw₀,hgen.first hchoose (hε'.2.trans (min_le_right _ _)) hp hw hQ rfl
    hσ hspec hgap hw₀ hw'.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
