module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.First

/-! A high marked comparison also controls a cut below two. Use the requested low energy for the reference subtraction and a larger auxiliary height for the marked remainder. -/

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
open Network.Flow
open Network.Eliminate (low)
open Low (layer)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ} {P : I → FieldLaw 2}
    {p D : ℝ}

abbrev dimK (K : Kernel 2) (Δ p : ℝ) := Module.finrank ℝ (layer K Δ p)

theorem upper [l.NeBot] (s : Spectrum Q Δ)
    (ha : Arbitrary l k δ Q Δ) (hd : Δ < p) (hq : p < D)
    (he : low Q Δ D = low Q Δ Δ)
    (hs : ∀ᶠ i in l, Data (P i) (k i) (δ i)) :
    ∀ᶠ i in l, FiniteDimensional ℝ (layer (k i) (δ i) p) ∧
      dimK (k i) (δ i) p ≤ Low.dim Q Δ Δ := by
  obtain ⟨B,hB,r,hr,hr',n,c,f,h⟩ := ha (max 2 D) (le_max_left _ _)
  have h₁ := one_lt_two.trans hB
  have ht := unit_inv h₁
  have ht' := inv_lt_one_of_one_lt₀ h₁
  have hD := s.positive.trans (hd.trans hq)
  have hrD : r < (B⁻¹)^D := hr'.trans_le
    (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (le_max_right _ _))
  obtain ⟨b,hb,hb'⟩ := exists_between (Real.rpow_lt_rpow_of_exponent_gt ht.1 ht' hq)
  obtain ⟨x,w,hx,hx'⟩ := Low.base s h₁ hd hD.le he hb
  have hn := h.norm hr (hrD.trans hb) hx
  have hp := Low.positive h hx'
  let u := fun i => labels (k i) (δ i) ∘ x
  let z := Cut.reference Q Δ ∘ x
  have hy (j) : Tendsto (fun i => ⟪u i j,u i j⟫) l (𝓝 ⟪z j,z j⟫) := h.pair _ _
  obtain ⟨A,_,hA⟩ := Cut.weighted_uniform (p := u) (z := z) hy w
  obtain ⟨L,_,hL⟩ := Low.probe_norm (f := u) (z := z) hy
  filter_upwards [hn,hp,hA,hL,hs] with i hi hj hu hv hsi
  have he' : Low.Evidence (k i) (δ i) B p b (max A L) x w :=
    ⟨hi,hj,hu.trans (le_max_left _ _),hv.trans (le_max_right _ _)⟩
  have hi' := he'.injective hsi h₁ hb' (le_refl p)
  refine ⟨FiniteDimensional.of_injective _ hi',?_⟩
  simpa only [dimK,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi'

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
