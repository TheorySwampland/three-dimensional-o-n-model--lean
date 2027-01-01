module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Trial

/-! A measured free state supplies a microscopic trial for every
cluster law. The cluster may be chosen before the tolerances. -/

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


theorem physical_trial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hε : 0 < ε') (hη : 0 < η) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), PhysicalTrial hν hS hp hQ hw ε' η σ := by
  filter_upwards [Chain.Scale.Cap.Physical.spectral (Spectrum.measured hν hS hp hw hQ),
    microscopic hν hS hp hQ hw hε hη] with σ hσ hm
  obtain ⟨c,ψ,hψ,hc,hi,e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hε',ha,hR,
    hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,τ₀,hτ₀,γ₀,hγ₀,hpacket⟩ := hm
  refine ⟨hσ.1,hσ.2.1,hσ.2.2,c,ψ,hψ,hc,hi,e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,
    hξ,hε',ha,hR,hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,τ₀,hτ₀,γ₀,hγ₀,?_⟩
  intro τ hτ α hα γ hγ
  obtain ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,haux,S₀,_,hgen⟩ :=
    hpacket τ hτ α hα γ hγ
  exact ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,haux,S₀,hgen.provides hν hS hp hw hQ hσ.1⟩

theorem trial_of_measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) :
    ∃ (Q : FieldLaw 2) (hQ : Q ∈ clusterLaws ν S p),
      ∀ ε' > (0:ℝ), ∀ η > (0:ℝ),
        ∀ᶠ σ in 𝓝[>] (0:ℝ), PhysicalTrial hν hS hp hQ hw ε' η σ := by
  obtain ⟨Q,hQ⟩ := cluster_nonempty hν hS hp
  exact ⟨Q,hQ,fun _ hε _ hη => physical_trial hν hS hp hQ hw hε hη⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
