module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Gap.Uniform
import Mathlib.Tactic.Linarith

/-! Choose the common marker heights and the norm of the ordinary response before choosing the curve of fields. -/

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

theorem SignedActive.uniform_supports (h : SignedActive Q Δ ψ e ξ τ) (hΔ : 0 < Δ)
    (hψ : (Sphere.magnetic ψ).localCell) (ρ : Group3 →* Equiv.Perm A)
    (hU : Marker e ψ ξ U) :
    ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧ ∃ a > τ, Spherical.Cell.SignedRecovery Q Δ ψ e ξ ζ a ∧
      ∃ lo > (0:ℝ), ∃ hi > (0:ℝ), ∃ B > (0:ℝ),
        ∀ {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
          {P : I → FieldLaw 2} {d : I → ℝ}, SignedArc l Q Δ ψ P d →
          ∀ᶠ k in l, 0 < d k ∧ d k + ζ/2 ≤ Δ+ζ ∧ Supports (P k) (d k) ψ U ρ a lo hi (Δ+ζ) B := by
  obtain ⟨ζ,hζ,hζ',a,ha,hr,lo,hl,hi,hh,h⟩ := h
  let C := fourth (normalizedLaw Q) ψ + 1
  have hC : 0 < C :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ => by positivity) one_pos
  refine ⟨ζ,hζ,hζ',a,ha,hr,lo,hl,hi,hh,1+hi*(1+C),by positivity,?_⟩
  intro I l _ _ P d hu
  obtain ⟨k,G,_,_,_,hdata⟩ := hu.2.2
  have hz : Δ < Δ+ζ/2 := lt_add_of_pos_right _ (half_pos hζ)
  filter_upwards [h ρ U hU l P d hu,hu.2.1,hdata,
    hu.1.eventually_const_lt hΔ,hu.1.eventually_lt_const hz] with j hj hc hv hd ht
  obtain ⟨hg,s,ho⟩ := hv
  exact ⟨hd,by linarith only [ht],fun _ _ h₁ h₂ h₃ h₄ =>
    actual_gap s hg ho hc hψ hl h₁ h₂ h₃ h₄ hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
