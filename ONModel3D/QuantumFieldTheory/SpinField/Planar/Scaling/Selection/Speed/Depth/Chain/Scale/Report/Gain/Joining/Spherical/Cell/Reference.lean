module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Lower

/-! A single fixed height and reference lower bound work for every family satisfying the magnetic arc hypotheses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Low (layer)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Network.Flow
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Stress.Fusion.Odd (Full)
open Recovery.Letter

variable {G : Reference.Source} {X Y : Sphere.Row}
    {ψ : RealTest} {p D : ℝ}
    {I : Type*} {l : Filter I} {δ : I → ℝ} {P : I → FieldLaw 2}
    {ν : Collision.State}

theorem base (s : Spectrum Q Δ) : Data (normalizedLaw Q) (normalizedKernel Q) Δ :=
  ⟨s.system.regular.products,s.system.moments,s.system.normalized,
    s.system.geometry.conformal,s.system.geometry.bounded⟩

theorem reference [l.NeBot] [l.IsCountablyGenerated]
    (s : Spectrum Q Δ) (ha : Sample ν (normalizedKernel Q)) (hf : Full (normalizedKernel Q) Δ)
    (h : Arc l Q Δ ψ P δ) (hd : Δ < p) (hD : p < D)
    (he : low Q Δ p = low Q Δ Δ) (he' : low Q Δ D = low Q Δ Δ)
    (hψ : (Sphere.magnetic ψ).localCell) {c : ℝ} (hc : c < size (normalizedKernel Q) Δ p hψ) :
    ∀ᶠ i in l, ∃ (L : Kernel 2) (H : Reference.Source), Data (P i) L (δ i) ∧
      Reference.Generates H (P i) ∧ Interaction.OrthogonalLaw (P i) ∧
      FiniteDimensional ℝ (layer L (δ i) p) ∧ dimK L (δ i) p ≤ 3 ∧
      c ≤ size L (δ i) p hψ ∧ fourth (P i) ψ ≤ fourth (normalizedLaw Q) ψ + 1 := by
  obtain ⟨ht,h₄,k,G,hk,hb,hu,hg⟩ := h
  have h₁ := hg.mono fun _ hi => hi.2.1
  have hv := upper s hu hd hD he' h₁
  let _ := s.system.finite p
  have hm := Motion.of_point (base s) h₁ ht hk
  have hn := size_limit hm hb hψ (s.positive.trans hd).le hd hD he
    (he'.trans he.symm) (hv.mono fun _ hi => hi.1)
  filter_upwards [hg,h₄,hv,hn.eventually_const_le hc] with i hi hi' hv' hn'
  exact ⟨k i,G i,hi.2.1,hi.1,hi.2.2,hv'.1,hv'.2.trans (first s ha hf),hn',hi'⟩

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
