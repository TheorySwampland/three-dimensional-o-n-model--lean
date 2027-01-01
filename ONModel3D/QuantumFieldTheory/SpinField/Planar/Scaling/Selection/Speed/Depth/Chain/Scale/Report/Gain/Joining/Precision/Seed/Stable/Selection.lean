module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Routed

/-! Select a common measured trial on every late multiple of a specified short period. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical Filter MeasureTheory NonGaussian
open Equator.Law (dimension)
open Chain.Scale.Report.Gain.Ladder (width_tri)
open Network.Eliminate (low)
open Network.Flow (Spectrum)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {η ε' : ℝ}

set_option maxHeartbeats 2600000
set_option maxRecDepth 5120
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000


open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (First)

theorem routed_trial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hε : 0 < ε') (hη : 0 < η) {a₀ : ℕ} (ha₀ : 0 < a₀) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), RoutedTrial hν hS hp hQ hw ε' η a₀ σ := by
  obtain ⟨b,a,δ₁,hδ₁,hδb,ε₁,hε₁,hεδ,hεa,had,hcmp,ht⟩ :=
    trial_threshold hν hS hp hQ hw hε hη
  filter_upwards [ht] with σ hσ
  obtain ⟨hσ,hspec,hgap,c,ψ,hψ,hc,hi,e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hfreq,he,ha,hR,
    hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,τ₀,hτ₀,γ₀,hγ₀,hpacket⟩ := hσ
  have hε' := he.2.trans hεδ
  refine ⟨δ₁,hδ₁,hσ,hspec,hgap,c,ψ,hψ,hc,hi,e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,
    hξ,hfreq,⟨he.1,he.2.trans hε₁.2⟩,hε',had ε he.2,a,b,he.2.trans hεa,hδb,hcmp,
    ha,hR,hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,
    τ₀,hτ₀,γ₀,hγ₀,?_⟩
  intro τ hτ α hα γ hγ
  obtain ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,haux,S₀,hfirst⟩ :=
    hpacket τ hτ α hα.1 γ hγ
  refine ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,haux,S₀,?_⟩
  have hu : Tendsto (fun k : ℕ => a₀*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k ha₀) tendsto_id
  filter_upwards [eventually_gt_atTop 0,hu.eventually haux,hu.eventually hfirst,
    hu.eventually hcmp] with k hk haux' hfirst' hd
  refine ⟨hk,?_⟩
  intro w m Γ
  obtain ⟨htest,hu',hv⟩ := haux'
  exact ⟨(width_tri _).trans (pow_mul _ _ _),htest,hu',hv,hfirst'.2.route htest hp hQ hc
    hd hδ₁.1 hε' hδb (he.2.trans hεa) hα.2 ha hi hg hD⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
