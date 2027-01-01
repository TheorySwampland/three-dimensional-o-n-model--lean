module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Synchronize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Frequency
import Mathlib.Tactic.Linarith
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Frequency

/-! Carry one signed recovery, signed validity and the reflected interval throughout the trial. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Joining.Packet (SignedValid)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Letter.Restart.Symmetry (bits Group3)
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

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {η ε' : ℝ}

set_option maxHeartbeats 800000 in
theorem signed_height_interval (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hc : (joint hν S p Q c).NeBot)
    (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ) (hi : Invariant ψ) (hε : 0 < ε')
    (hsel : ∀ ε > (0:ℝ), Selected hν hS p Q (Equator.Law.dimension p Q) c hψ.interior ε η)
    (hC : ∀ e, Radial.Magnetic.Word.Restore.SiteData.SignedSynchronized Q (Equator.Law.dimension p Q)
      (Joining.Packet.probe Q c ψ) e) :
    let Δ := Equator.Law.dimension p Q
    let s := of_measured hν hS hp hw hQ
    ∃ (e : Tag.Gain) (ξ : ℝ) (q r : ℕ)
      (A : Type) (_ : Fintype A) (_ : MeasurableSpace A) (_ : MeasurableSingletonClass A)
      (_ : Nonempty A) (f : Piece.Row q r → RealTest) (R : Tag.Vector (Piece.Row q r) → Law A)
      (ε d : ℝ) (h : Tag.Fits ν ε f R e d) (ρ : Group3 →* Equiv.Perm A),
    0 < ξ ∧ Radial.Magnetic.Word.Magnet.Frequency ν ψ e ξ ∧ ε ∈ Set.Ioc (0:ℝ) ε' ∧ Adapted f R ρ ∧ HarmonicStart R ∧
    let s₀ := start s c ψ e ξ
    let T := reader h ψ ξ
    0 < s₀ ∧ Cell (bits ρ) (rebase Q c T) ∧
    ∃ θ > (0:ℝ), ∃ δ > (0:ℝ), ∃ κ > (0:ℝ), ∃ U : ℝ → Reader (A × Tag.Bits),
    let a := radius s₀ κ δ
    let V := fun y => rebase Q c (U y)
    Segment (bits ρ) T (T.law 0) s₀ κ δ a U ∧
    (∀ y, |y-s₀| ≤ a → Cell (bits ρ) (V y) ∧ coefficient s (V y) = y) ∧
    ∃ τ₀ ∈ Set.Ioc (0:ℝ) (θ/2),
    Radial.Magnetic.Word.Restore.SiteData.SignedActive Q Δ
      (Chain.Scale.Report.Gain.Joining.Packet.probe Q c ψ) e ξ τ₀ ∧
    ∃ γ₀ ∈ Set.Ioc (0:ℝ) (1/4),
    ∀ τ ∈ Set.Ioc (0:ℝ) τ₀, ∀ α > (0:ℝ), ∀ γ ∈ Set.Ioc (0:ℝ) γ₀,
    Chain.Scale.Nearby.separates hν S p Q ψ e ξ (min τ (δ/2)) ∧
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ (n : ℕ) (g : ↥(box n) → RealTest), Arranged g ∧
    (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
    ∃ (D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
      (B H χ : ℝ), Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D ∧
      Trigonometric D ∧
      ∀ᶠ j : ℕ in atTop, let m := tri j
        let Γ := step Δ (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
        Prepared hν hS p Q Δ c h hψ.interior ρ ξ θ δ τ α γ t g D m ∧
        Runs hν hS p Q c h hψ.interior ξ g m ((width m:ℝ)^Δ) t D η ∧
        Estimate s₀ a (fun y => coefficient s (Γ (V y))) ∧
        (∀ y, |y-s₀| ≤ a → Cell (bits ρ) (Γ (V y))) ∧
        SignedValid Q Δ c ψ (bits ρ) T (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ ∧
        ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧ ∃ a > τ,
          Joining.Spherical.Cell.SignedRecovery Q Δ (Joining.Packet.probe Q c ψ) e ξ ζ a := by
  intro Δ s
  have hcal (e) : Joining.Spherical.Cell.SignedChoice Q Δ (Joining.Packet.probe Q c ψ) e := by
    obtain ⟨b,hb,hs⟩ := hC e
    refine ⟨b,hb,fun ξ hξ => ?_⟩
    obtain ⟨ζ,hζ,h₁,a,ha,M,hM,h,_⟩ := hs ξ hξ
    exact ⟨ζ,hζ,h₁,a,ha,M,hM,h⟩
  let P := fun e ξ => Radial.Magnetic.Word.Magnet.Frequency ν ψ e ξ ∧ 0 < start s c ψ e ξ ∧ ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧ ∃ a > (0:ℝ),
    Joining.Spherical.Cell.SignedRecovery Q Δ (Joining.Packet.probe Q c ψ) e ξ ζ a ∧
    Radial.Magnetic.Word.Restore.SiteData.SignedSpread Q Δ (Joining.Packet.probe Q c ψ) e ξ ζ a
  have hP (e : Tag.Gain) : ∃ b > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) b, P e ξ := by
    obtain ⟨b,hb,hs⟩ := hC e
    obtain ⟨z,hz,hpos⟩ := positive s c hψ e
    obtain ⟨d,hd,hf⟩ := Radial.Magnetic.Word.Magnet.frequency hν hψ.positive hψ.nonneg e
    refine ⟨min (min b z) d,lt_min (lt_min hb hz) hd,fun ξ hξ => ?_⟩
    have hfreq := hf ξ ⟨hξ.1,hξ.2.trans (min_le_right _ _)⟩
    have hξ : ξ ∈ Set.Ioc (0:ℝ) (min b z) := ⟨hξ.1,hξ.2.trans (min_le_left _ _)⟩
    obtain ⟨ζ,hζ,h₁,a,ha,_,_,_,h⟩ := hs ξ ⟨hξ.1,hξ.2.trans (min_le_left _ _)⟩
    exact ⟨hfreq,hpos ξ ⟨hξ.1,hξ.2.trans (min_le_right _ _)⟩,ζ,hζ,h₁,a,ha,h⟩
  obtain ⟨e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,h₀,hε',ha,hR,θ,hθ,δ,hδ,τ₀,hτ₀,hpacket⟩ :=
    Lookup.signed_synchronized_real_with hν hS hp hQ hw hc hψ hi hε hsel hcal P hP
  obtain ⟨hfreq,h₀,ζ,hζ,hζ₁,R₀,hR₀,hrec,hspread⟩ := h₀
  obtain ⟨hT,κ,hκ,U,hU,hV,u,hu,γ₀,hγ₀,hestimate⟩ :=
    chart hν hS hp hQ s hc h hψ.interior ha hi hξ h₀ hδ
  refine ⟨e,ξ,q,r,A,fa,ma,sa,na,f,R,ε,d,h,ρ,hξ,hfreq,hε',ha,hR,
    h₀,hT,θ,hθ,δ,hδ,κ,hκ,U,hU,hV,min τ₀ (min u (R₀/2)),
    ⟨lt_min hτ₀.1 (lt_min hu (half_pos hR₀)),(min_le_left _ _).trans hτ₀.2⟩,
    ⟨ζ,hζ,hζ₁,R₀,(min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
      (half_lt_self hR₀)),hrec,hspread⟩,γ₀,hγ₀,?_⟩
  intro τ hτ α hα γ hγ
  obtain ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,hprep⟩ :=
    hpacket τ ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩ α hα γ ⟨hγ.1,hγ.2.trans hγ₀.2⟩
  refine ⟨hsep,t,ht,n,g,hg,hg',D,B,H,χ,hD,htr,?_⟩
  filter_upwards [hprep] with j hj
  obtain ⟨h₁,h₂⟩ := hestimate (hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))) hγ.2 hg hD hj.1
  have hτ' : τ < R₀ := (hτ.2.trans ((min_le_right _ _).trans
    (min_le_right _ _))).trans_lt (half_lt_self hR₀)
  exact ⟨hj.1,hj.2.1,h₁,h₂,hj.2.2,ζ,hζ,hζ₁,R₀,hτ',hrec⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
