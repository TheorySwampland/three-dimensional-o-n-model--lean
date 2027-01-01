module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Provision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Synchronized

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Interval
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence
import Mathlib.Tactic.Linarith

/-! One microscopic trial with a uniform magnetic charge. The aperture, chart,
support and reader all use the very same marked law. -/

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
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Provides Generates generate)
open Network.Flow (Spectrum)
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 5120
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

def ChargedTrial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (ε' η σ : ℝ) : Prop :=
    0 < σ ∧ dimension p Q + 4*σ < 3/2 ∧
    low Q (dimension p Q) (dimension p Q+4*σ) = low Q (dimension p Q) (dimension p Q) ∧
    ∃ (c : Spacing) (ψ : RealTest) (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ),
      (joint hν S p Q c).NeBot ∧ Invariant ψ ∧
    let Δ := Equator.Law.dimension p Q
    let s := of_measured hν hS hp hw hQ
    ∃ (e : Tag.Gain) (ξ : ℝ) (q r : ℕ)
      (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (_ : Nonempty A) (f : Piece.Row q r → RealTest) (R : Tag.Vector (Piece.Row q r) → Law A)
      (ε d : ℝ) (h : Tag.Fits ν ε f R e d) (ρ : Group3 →* Equiv.Perm A),
    0 < ξ ∧ Radial.Magnetic.Word.Magnet.Frequency ν ψ e ξ ∧ ε ∈ Set.Ioc (0:ℝ) ε' ∧ Adapted f R ρ ∧ HarmonicStart R ∧
    let s₀ := start s c ψ e ξ
    let T := reader h ψ ξ
    ∃ hs₀ : 0 < s₀, Cell (bits ρ) (rebase Q c T) ∧
    ∃ θ > (0:ℝ), ∃ δ > (0:ℝ), ∃ κ > (0:ℝ), ∃ U : ℝ → Reader (A × Tag.Bits),
    let a := radius s₀ κ δ
    let V := fun y => rebase Q c (U y)
    ∃ hU : Segment (bits ρ) T (T.law 0) s₀ κ δ a U,
    (∀ y, |y-s₀| ≤ a → Cell (bits ρ) (V y) ∧ coefficient s (V y) = y) ∧
    ∃ τ₀ ∈ Set.Ioc (0:ℝ) (θ/2), ∃ γ₀ ∈ Set.Ioc (0:ℝ) (1/4),
    ∀ τ ∈ Set.Ioc (0:ℝ) τ₀, ∀ α > (0:ℝ), ∀ γ ∈ Set.Ioc (0:ℝ) γ₀,
    Chain.Scale.Nearby.separates hν S p Q ψ e ξ (min τ (δ/2)) ∧
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ (n : ℕ) (g : ↥(box n) → RealTest), Arranged g ∧
    (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
    ∃ (D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
      (B H χ : ℝ), Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D ∧
      Trigonometric D ∧
      let aux := Evidence hν hS p Q Δ c h hψ.interior ρ ξ θ δ τ α γ t g D η σ
      (∀ᶠ j in atTop, let m := tri j
        let Γ := step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
        aux m ∧ Estimate s₀ a (fun y => coefficient s (Γ (V y))) ∧
        ∀ y, |y-s₀| ≤ a → Cell (bits ρ) (Γ (V y))) ∧
      ∃ S₀ : Support ψ f g D,
        Provides Q Δ σ (Spectrum.measured hν hS hp hw hQ) S₀ ρ (rebase Q c T)
          (sub_pos.mpr (hU.small.trans_lt (half_lt_self hs₀))) aux

theorem charged_trial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hε : 0 < ε') (hη : 0 < η) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ChargedTrial hν hS hp hQ hw ε' η σ := by
  filter_upwards [Chain.Scale.Cap.Physical.spectral (Spectrum.measured hν hS hp hw hQ)]
    with σ hgap'
  obtain ⟨hσ,hspec,hgap⟩ := hgap'
  obtain ⟨c,hc⟩ := Meet.Restart.joint_neBot hν hS hp hQ
  obtain ⟨ψ,hψ,hi⟩ := Recovery.Letter.Restart.Symmetry.probe
    (nondegenerate_map_smul (cluster_unit hν hS hp hQ).1 c.property)
  obtain ⟨ε₀,hε₀,hst⟩ := stationary_packet hν hS hp hw
  obtain ⟨ε₂,hε₂,hverified⟩ := Radial.Magnetic.Word.Survey.verified hν Current.bounded_twist
  obtain ⟨ε₁,hε₁,havail⟩ := Chain.Scale.Cap.Physical.tolerance hν hS hp hw (lt_min (lt_min hε hε₂) hε₀)
  have hsel := fun ε (he : 0 < ε) => Chain.Scale.Report.Gain.Ladder.select
    hν hS hp hQ (of_measured hν hS hp hw hQ).covariance hc hψ he hη
  obtain ⟨e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hfreq,h₀,ha,hR,hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,
    τ₀,hτ₀,γ₀,hγ₀,hpacket⟩ := magnetic_interval.{0} hν hS hp hQ hw hc hψ hi hε₁.1 hsel (Chain.Scale.Report.Gain.Joining.Packet.Signal.choice.{0} hν hS hp hQ hw hψ)
  have he := h₀.2.trans hε₁.2
  obtain ⟨z,hz,hz'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Radial.Magnetic.Word.Seed.amplitude_positive (of_measured hν hS hp hw hQ) c h hξ hs hT)
  refine ⟨hσ,hspec,hgap,c,ψ,hψ,hc,hi,e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hfreq,
    ⟨h₀.1,he.trans ((min_le_left _ _).trans (min_le_left _ _))⟩,ha,hR,hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,
    min τ₀ z,⟨lt_min hτ₀.1 hz,(min_le_left _ _).trans hτ₀.2⟩,γ₀,hγ₀,?_⟩
  intro τ hτ α hα γ hγ
  obtain ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,hprep⟩ := hpacket τ
    ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩ α hα γ hγ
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
    obtain ⟨_,hsD⟩ := hD.stable
    have hiD := Lookup.Symmetry.influence ψ f g hsD
      (show dimension p Q < 3/2 by linarith only [hspec,hσ]) (16*8^3)
    filter_upwards [hprep,Chain.Scale.Report.Gain.Ladder.tri_top.eventually hiD] with j hready hsm
    obtain ⟨hu,hr,hest,hcell,hvalid,hrec⟩ := hready
    obtain ⟨v,hv,⟨s⟩⟩ := hst hQ (he.trans (min_le_right _ _)) hu
    have hav := havail hQ s h₀.2 hv.visits
    have hver := hverified v (he.trans ((min_le_left _ _).trans (min_le_right _ _))) hv.visits
    have hpos := hz' ⟨hτ.1,hτ.2.trans (min_le_right _ _)⟩ _ v hv.marked
    obtain ⟨fields,hfields⟩ := physical_fields s.coordinates
      (Radial.Magnetic.Word.Seed.physical v hv.action hpos) hν hS hp hQ hw hσ hspec hgap
      rfl s.neutral s.outer s.inner hav
    refine ⟨⟨hu,hr,hrec,hvalid,hsm,v,s,hv,hpos,fields,hav,hver,?_,hfields⟩,hest,hcell⟩
    rw [hfields]
    exact Selection.Letter.Period.Magnetic.Short.Spin.physical_cubic v hv.action hpos
  obtain ⟨S₀⟩ := Chain.Scale.Report.Gain.Joining.Calibration.Stationary.support h hψ.margin hg' htr
  have hfull := (Radial.Magnetic.Spin.measured hν hS hp hw hQ).2.2
  have hgen : Generates Q Δ σ (Spectrum.measured hν hS hp hw hQ) S₀ ρ
      (rebase Q c (reader h ψ ξ)) (sub_pos.mpr (hU.small.trans_lt (half_lt_self hs))) aux :=
    generate (Spectrum.measured hν hS hp hw hQ) hσ hspec hgap
      hfull S₀ hR hs hU hV haux
  exact ⟨haux,S₀,hgen.provides hν hS hp hw hQ hσ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian Filter
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {η ε' : ℝ}

abbrev MagneticTrial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (ε' η σ : ℝ) :=
  Chain.Lookup.Symmetry.Interval.Leg.ChargedTrial hν hS hp hQ hw ε' η σ

theorem physical_trial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hε : 0 < ε') (hη : 0 < η) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), MagneticTrial hν hS hp hQ hw ε' η σ :=
  Chain.Lookup.Symmetry.Interval.Leg.charged_trial hν hS hp hQ hw hε hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
