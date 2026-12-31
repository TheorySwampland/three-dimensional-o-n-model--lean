module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Choice
import Mathlib.Tactic.Linarith
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Choose the admissible restart tolerance before the auxiliary windows and table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

universe u
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Joining.Packet (Valid)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Letter.Restart.Symmetry (bits Group3)
open Critical Filter MeasureTheory NonGaussian Stress
open Meet.Restart
open Letter.Packet.Field
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Equator.Window.Prediction (gap)
open Selection.Letter.Period.Magnetic (Trigonometric)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ} {ψ : RealTest}

set_option maxHeartbeats 800000 in
theorem packet_real (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p) :
    let Δ := Equator.Law.dimension p Q
    ∃ ε₀ > (0:ℝ), ∀ {c : Spacing} {ψ : RealTest} (e : Tag.Gain),
    (joint hν S p Q c).NeBot → ∀ (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ),
    Invariant ψ → Joining.Spherical.Cell.Choice.{u} Q Δ (Joining.Packet.probe Q c ψ) e → ∀ z > (0:ℝ), ∃ ξ ∈ Set.Ioc (0:ℝ) z,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
      {ε d : ℝ} {ρ : Group3 →* Equiv.Perm A} (h : Tag.Fits ν ε f R e d),
    ε ≤ ε₀ → Adapted f R ρ →
    ∃ θ > (0:ℝ), ∃ δ > (0:ℝ), ∃ τ₀ ∈ Set.Ioc (0:ℝ) (θ/2),
    ∀ τ ∈ Set.Ioc (0:ℝ) τ₀, ∀ η > (0:ℝ), ∀ γ ∈ Set.Ioc (0:ℝ) (1/4),
    Chain.Scale.Nearby.separates hν S p Q ψ e ξ (min τ (δ/2)) ∧
    ∃ t ∈ Set.Ioc (0:ℝ) 1, ∃ (n : ℕ) (g : ↥(box n) → RealTest), Arranged g ∧
    (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
    ∃ (D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits))
      (B H χ : ℝ), Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D ∧
      Trigonometric D ∧
      ∀ᶠ m : ℕ in atTop, Prepared hν hS p Q Δ c h hψ.interior ρ ξ θ δ τ η γ t g D m ∧
        Valid.{u} Q Δ c ψ (bits ρ) (Tagged.reader h ψ ξ) (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ := by
  intro Δ
  have s := Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ
  obtain ⟨ε₀,hε₀,hmodel⟩ := model hν hS hp hQ s
  refine ⟨ε₀,hε₀,?_⟩
  intro c ψ e hc hψ hi hC z hz
  obtain ⟨z₀,hz₀,hchoose⟩ := Lookup.choose_real hν hS hp hQ s.covariance hc e hψ hi s.positive hC
  obtain ⟨ξ,r₀,hξ,hξ',hr₀,hres,hsep⟩ :=
    Chain.Scale.Nearby.parameters hν hS hp hw hQ hc hψ e (lt_min hz hz₀)
  refine ⟨ξ,⟨hξ,hξ'.trans (min_le_left _ _)⟩,?_⟩
  intro A _ _ _ _ q r f R ε d ρ h hε ha
  obtain ⟨θ,hθ,δ,hδ,w,hw₀,ht⟩ := hchoose ξ ⟨hξ,hξ'.trans (min_le_right _ _)⟩ h
  refine ⟨θ,hθ,δ,hδ,min r₀ (min (w/2) (θ/2)),
    ⟨lt_min hr₀ (lt_min (half_pos hw₀) (half_pos hθ)),(min_le_right _ _).trans (min_le_right _ _)⟩,?_⟩
  intro τ hτ η hη γ hγ
  have ht₀ : τ ≤ r₀ := hτ.2.trans (min_le_left _ _)
  have hτ' : τ < w := (hτ.2.trans ((min_le_right _ _).trans
    (min_le_left _ _))).trans_lt (half_lt_self hw₀)
  obtain ⟨t,ht',n,g,hg,hg',D,B,H,χ,hD,htr,hprep⟩ :=
    ht τ η γ hτ.1 hτ' hη hγ.1 (hγ.2.trans (by norm_num))
  refine ⟨hsep _ ((min_le_left _ _).trans ht₀),t,ht',n,g,hg,hg',D,B,H,χ,hD,htr,?_⟩
  obtain ⟨_,hs⟩ := hD.stable
  have hΔ := (Tagged.dimension hν hS hp hQ s.covariance).2
  have hv := Symmetry.influence ψ f g hs (by linarith only [hΔ] : Δ < 3/2) (16*8^3)
  obtain ⟨a,ha₀,ha₁,hmargin⟩ := Symmetry.margin h hψ hg'
  filter_upwards [hprep,hv,hmargin] with m hu hsmall hm
  obtain ⟨hm₂,u,hnear,hgap,hready,hwall,hvalid⟩ := hu
  obtain ⟨v,hw'⟩ := hmodel hc hε ha hi hg hδ hD hm₂ u hready
    (Symmetry.weaken hγ.2 hwall) ⟨a,ha₀,ha₁,hm _ D⟩ hsmall
  obtain ⟨hi',he'⟩ := hres v (fun j => (hw'.marked j).trans ht₀)
  exact ⟨⟨hm₂,u,hnear,hgap,hready,hwall,v,hw',hi',he',Low.setup hν hS hp hQ hi' he'⟩,hvalid ρ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
