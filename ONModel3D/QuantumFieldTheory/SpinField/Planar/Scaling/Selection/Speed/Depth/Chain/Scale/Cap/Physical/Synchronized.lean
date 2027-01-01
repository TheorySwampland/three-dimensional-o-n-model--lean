module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Microscopic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! Build the marked homogeneous trial from the same physical seed that
witnesses the observed channel. The spectral gap may be chosen arbitrarily
small on the positive side. -/

@[expose] public section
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
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Generates generate)
open Network.Flow (Spectrum)
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 5120
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

theorem microscopic_of_gap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    {σ : ℝ} (hσ : 0 < σ) (hspec : dimension p Q + 4*σ < 3/2)
    (hgap : low Q (dimension p Q) (dimension p Q+4*σ) = low Q (dimension p Q) (dimension p Q))
    (hε : 0 < ε') (hη : 0 < η) : Microscopic hν hS hp hQ hw ε' η σ := by
  obtain ⟨c,ψ,hψ,hc,hi,e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hε',ha,hR,
    hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,τ₀,hτ₀,γ₀,hγ₀,hpacket⟩ :=
      physical_signal hν hS hp hQ hw hσ hspec hgap hε hη
  refine ⟨c,ψ,hψ,hc,hi,e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hε',ha,hR,hs,hT,
    θ,hθ,δ,hδ,κ,hκ,U,hU,hV,τ₀,hτ₀,γ₀,hγ₀,?_⟩
  intro τ hτ α hα γ hγ
  obtain ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,hprep⟩ := hpacket τ hτ α hα γ hγ
  refine ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,?_⟩
  let Δ := dimension p Q
  let s := of_measured hν hS hp hw hQ
  let s₀ := start s c ψ e ξ
  let a := radius s₀ κ δ
  let V := fun y => rebase Q c (U y)
  let aux := Evidence hν hS p Q Δ c h hψ.interior ρ ξ θ δ τ α γ t g D η σ
  have haux : ∀ᶠ j in atTop, let m := tri j
      let Γ := step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
      aux m ∧ Estimate s₀ a (fun y => coefficient s (Γ (V y))) ∧
      ∀ y, |y-s₀| ≤ a → Cell (bits ρ) (Γ (V y)) := by
    filter_upwards [hprep 1 one_pos] with j hj
    rw [← one_mul j]
    obtain ⟨_,_,hp',hr,he,hcell,ho⟩ := hj
    exact ⟨⟨hp',hr,ho⟩,he,hcell⟩
  obtain ⟨S₀⟩ := Chain.Scale.Report.Gain.Joining.Calibration.Stationary.support h hψ.margin hg' htr
  have hfull := (Radial.Magnetic.Spin.measured hν hS hp hw hQ).2.2
  exact ⟨haux,S₀,S₀.margin,generate (Spectrum.measured hν hS hp hw hQ) hσ hspec hgap
    hfull S₀ hR hs hU hV haux⟩

theorem microscopic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hε : 0 < ε') (hη : 0 < η) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), Microscopic hν hS hp hQ hw ε' η σ := by
  filter_upwards [Chain.Scale.Cap.Physical.spectral (Spectrum.measured hν hS hp hw hQ)]
    with σ hσ
  exact microscopic_of_gap hν hS hp hQ hw hσ.1 hσ.2.1 hσ.2.2 hε hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
