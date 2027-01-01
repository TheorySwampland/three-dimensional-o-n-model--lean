module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Synchronize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Fields
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Verified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! The same synchronized channel supplies the real trial, positive
magnetic amplitude and smooth stationary coordinates. All three
conditions survive every sufficiently large ternary power. -/

public section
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

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 1024 in
theorem physical_signal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    {σ : ℝ} (hσ : 0 < σ) (hspec : dimension p Q + 4*σ < 3/2)
    (hgap : low Q (dimension p Q) (dimension p Q+4*σ) = low Q (dimension p Q) (dimension p Q))
    (hε : 0 < ε') (hη : 0 < η) :
    ∃ (c : Spacing) (ψ : RealTest) (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ),
      (joint hν S p Q c).NeBot ∧ Invariant ψ ∧
    let Δ := Equator.Law.dimension p Q
    let s := of_measured hν hS hp hw hQ
    ∃ (e : Tag.Gain) (ξ : ℝ) (q r : ℕ)
      (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (_ : Nonempty A) (f : Piece.Row q r → RealTest) (R : Tag.Vector (Piece.Row q r) → Law A)
      (ε d : ℝ) (h : Tag.Fits ν ε f R e d) (ρ : Group3 →* Equiv.Perm A),
    0 < ξ ∧ ε ∈ Set.Ioc (0:ℝ) ε' ∧ Adapted f R ρ ∧ HarmonicStart R ∧
    let s₀ := start s c ψ e ξ
    let T := reader h ψ ξ
    0 < s₀ ∧ Cell (bits ρ) (rebase Q c T) ∧
    ∃ θ > (0:ℝ), ∃ δ > (0:ℝ), ∃ κ > (0:ℝ), ∃ U : ℝ → Reader (A × Tag.Bits),
    let a := radius s₀ κ δ
    let V := fun y => rebase Q c (U y)
    Segment (bits ρ) T (T.law 0) s₀ κ δ a U ∧
    (∀ y, |y-s₀| ≤ a → Cell (bits ρ) (V y) ∧ coefficient s (V y) = y) ∧
    ∃ τ₀ ∈ Set.Ioc (0:ℝ) (θ/2), ∃ γ₀ ∈ Set.Ioc (0:ℝ) (1/4),
    ∀ τ ∈ Set.Ioc (0:ℝ) τ₀, ∀ α > (0:ℝ), ∀ γ ∈ Set.Ioc (0:ℝ) γ₀,
    Chain.Scale.Nearby.separates hν S p Q ψ e ξ (min τ (δ/2)) ∧
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ (n : ℕ) (g : ↥(box n) → RealTest), Arranged g ∧
    (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
    ∃ (D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
      (B H χ : ℝ), Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D ∧
      Trigonometric D ∧
      ∀ a : ℕ, 0 < a → ∀ᶠ l : ℕ in atTop, let m := tri (a*l)
        let Γ := step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
        0 < l ∧ width m = (3^a)^l ∧
        Prepared hν hS p Q Δ c h hψ.interior ρ ξ θ δ τ α γ t g D m ∧
        Runs hν hS p Q c h hψ.interior ξ g m ((width m:ℝ)^Δ) t D η ∧
        Estimate s₀ (radius s₀ κ δ) (fun y => coefficient s (Γ (V y))) ∧
        (∀ y, |y-s₀| ≤ radius s₀ κ δ → Cell (bits ρ) (Γ (V y))) ∧
        (∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧ ∃ a > τ,
          Chain.Scale.Report.Gain.Joining.Spherical.Cell.Recovery.{0} Q Δ
            (Chain.Scale.Report.Gain.Joining.Packet.probe Q c ψ) e ξ ζ a) ∧
        Valid.{0} Q Δ c ψ (bits ρ) T (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ ∧
        Selection.Letter.Packet.Field.Small (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) ∧
        ∃ (v : Model Q Δ m (A × Tag.Bits)) (s : Stationary v)
          (hv : Witness hν S p c h ψ ξ τ g t D ρ v)
          (hp₀ : 0 < entry v.system v.W 0 0) (u : Fields s.coordinates (Δ+2*σ)),
          Available s.setup ∧ Radial.Magnetic.Word.Survey.Verified v ∧ u.seed.Cubic ∧
          u.seed = Radial.Magnetic.Word.Seed.physical v hv.action hp₀ := by
  obtain ⟨c,hc⟩ := Meet.Restart.joint_neBot hν hS hp hQ
  obtain ⟨ψ,hψ,hi⟩ := Recovery.Letter.Restart.Symmetry.probe
    (nondegenerate_map_smul (cluster_unit hν hS hp hQ).1 c.property)
  obtain ⟨ε₀,hε₀,hst⟩ := stationary_packet hν hS hp hw
  obtain ⟨ε₂,hε₂,hverified⟩ := Radial.Magnetic.Word.Survey.verified hν Current.bounded_twist
  obtain ⟨ε₁,hε₁,havail⟩ := Chain.Scale.Cap.Physical.tolerance hν hS hp hw (lt_min (lt_min hε hε₂) hε₀)
  have hsel := fun ε (he : 0 < ε) => Chain.Scale.Report.Gain.Ladder.select
    hν hS hp hQ (of_measured hν hS hp hw hQ).covariance hc hψ he hη
  obtain ⟨e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,h₀,ha,hR,hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,
    τ₀,hτ₀,γ₀,hγ₀,hpacket⟩ := synchronized_real.{0} hν hS hp hQ hw hc hψ hi hε₁.1 hsel (Chain.Scale.Report.Gain.Joining.Packet.Signal.choice.{0} hν hS hp hQ hw hψ)
  have he := h₀.2.trans hε₁.2
  obtain ⟨z,hz,hz'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Radial.Magnetic.Word.Seed.amplitude_positive (of_measured hν hS hp hw hQ) c h hξ hs hT)
  refine ⟨c,ψ,hψ,hc,hi,e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,
    ⟨h₀.1,he.trans ((min_le_left _ _).trans (min_le_left _ _))⟩,ha,hR,hs,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,
    min τ₀ z,⟨lt_min hτ₀.1 hz,(min_le_left _ _).trans hτ₀.2⟩,γ₀,hγ₀,?_⟩
  intro τ hτ α hα γ hγ
  obtain ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,hprep⟩ := hpacket τ
    ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩ α hα γ hγ
  refine ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,?_⟩
  intro a ha
  have htend : Tendsto (fun l : ℕ => a*l) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i ha) tendsto_id
  obtain ⟨_,hsD⟩ := hD.stable
  have hiD := Lookup.Symmetry.influence ψ f g hsD
    (show dimension p Q < 3/2 by linarith only [hspec,hσ]) (16*8^3)
  have htop := Chain.Scale.Report.Gain.Ladder.tri_top.comp htend
  filter_upwards [eventually_gt_atTop 0,htend.eventually hprep,htop.eventually hiD] with l hl hready hsm
  obtain ⟨hu,hr,hest,hcell,hvalid,hrec⟩ := hready
  obtain ⟨v,hv,⟨s⟩⟩ := hst hQ (he.trans (min_le_right _ _)) hu
  have hav := havail hQ s h₀.2 hv.visits
  have hver := hverified v (he.trans ((min_le_left _ _).trans (min_le_right _ _))) hv.visits
  have hpos := hz' ⟨hτ.1,hτ.2.trans (min_le_right _ _)⟩ _ v hv.marked
  obtain ⟨fields,hfields⟩ := physical_fields s.coordinates
    (Radial.Magnetic.Word.Seed.physical v hv.action hpos) hν hS hp hQ hw hσ hspec hgap
    rfl s.neutral s.outer s.inner hav
  refine ⟨hl,(width_tri _).trans (pow_mul _ _ _),hu,hr,hest,hcell,hrec,hvalid,hsm,v,s,hv,
    hpos,fields,hav,hver,?_,hfields⟩
  rw [hfields]
  exact Selection.Letter.Period.Magnetic.Short.Spin.physical_cubic v hv.action hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
