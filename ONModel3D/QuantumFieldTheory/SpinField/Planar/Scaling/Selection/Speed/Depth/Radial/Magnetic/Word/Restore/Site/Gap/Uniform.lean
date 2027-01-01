module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Gap.Limit
import Mathlib.Tactic.Linarith

/-! Choose the strict gain and all constants before taking the stationary limit.
Read both the recovery and the reflected estimate at one active frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open Meet.Calibration (square_eq second_of_norm)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {R : ℝ}
    {f g : Field 2 → ℝ}

open Critical.Interaction (Kernel radius)
open Spherical Spherical.Cell
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)

variable {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {U W : Reader (A × Tag.Bits)} {ψ : RealTest} {i : Fin 2}
    {p c a b lo hi : ℝ} {ρ : Group3 →* Equiv.Perm A}
    (s : Data μ K δ) (hg : Reference.Generates G μ)

open Equator.Rigid (normalizedLaw)

variable {Q : FieldLaw 2} {Δ ξ ζ τ : ℝ} {e : Tag.Gain}
    {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    {P : I → FieldLaw 2} {d : I → ℝ}

def Supports (μ : FieldLaw 2) (δ : ℝ) (ψ : RealTest) (U : Reader (A × Tag.Bits))
    (ρ : Group3 →* Equiv.Perm A) (a lo hi p B : ℝ) : Prop :=
  ∀ W : Reader (A × Tag.Bits), ∀ z < (1/2:ℝ),
    Inside W z → Letter.Packet.Field.Symmetry.Almost (bits ρ) μ W →
    Near μ U a W → ∃ c ∈ Set.Icc lo hi, Gap μ W δ ψ c p B

theorem SignedSpread.supports (h : SignedSpread Q Δ ψ e ξ ζ a) (hζ : 0 < ζ)
    (hΔ : 0 < Δ) (hψ : (Sphere.magnetic ψ).localCell)
    (ρ : Group3 →* Equiv.Perm A) (hU : Marker e ψ ξ U) (hu : SignedArc l Q Δ ψ P d) :
    ∃ lo > (0:ℝ), ∃ hi > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ k in l,
      0 < d k ∧ d k + ζ/2 ≤ Δ+ζ ∧ Supports (P k) (d k) ψ U ρ a lo hi (Δ+ζ) B := by
  obtain ⟨lo,hl,hi,hh,h⟩ := h
  let C := fourth (normalizedLaw Q) ψ + 1
  have hC : 0 < C :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ => by positivity) one_pos
  obtain ⟨k,G,_,_,_,hdata⟩ := hu.2.2
  refine ⟨lo,hl,hi,hh,1 + hi*(1+C),by positivity,?_⟩
  have hz : Δ < Δ+ζ/2 := lt_add_of_pos_right _ (half_pos hζ)
  filter_upwards [h ρ U hU l P d hu,hu.2.1,hdata,
    hu.1.eventually_const_lt hΔ,hu.1.eventually_lt_const hz] with j hj hc hv hd ht
  obtain ⟨hg,s,ho⟩ := hv
  exact ⟨hd,by linarith only [ht],fun _ _ h₁ h₂ h₃ h₄ =>
    actual_gap s hg ho hc hψ hl h₁ h₂ h₃ h₄ hj⟩

theorem Supports.weaken {B a' : ℝ} (h : Supports μ δ ψ U ρ a lo hi p B)
    (ha : a' ≤ a) : Supports μ δ ψ U ρ a' lo hi p B := by
  intro W z hz hw he hn
  exact h W z hz hw he (lt_of_lt_of_le hn ha)

theorem SignedActive.supports (h : SignedActive Q Δ ψ e ξ τ) (hΔ : 0 < Δ)
    (hψ : (Sphere.magnetic ψ).localCell) (ρ : Group3 →* Equiv.Perm A)
    (hU : Marker e ψ ξ U) (hu : SignedArc l Q Δ ψ P d) :
    ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧ ∃ a > τ, Spherical.Cell.SignedRecovery Q Δ ψ e ξ ζ a ∧
      ∃ lo > (0:ℝ), ∃ hi > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ k in l,
        0 < d k ∧ d k + ζ/2 ≤ Δ+ζ ∧ Supports (P k) (d k) ψ U ρ a lo hi (Δ+ζ) B := by
  obtain ⟨ζ,hζ,h₁,a,ha,hr,hb⟩ := h
  exact ⟨ζ,hζ,h₁,a,ha,hr,hb.supports hζ hΔ hψ ρ hU hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
