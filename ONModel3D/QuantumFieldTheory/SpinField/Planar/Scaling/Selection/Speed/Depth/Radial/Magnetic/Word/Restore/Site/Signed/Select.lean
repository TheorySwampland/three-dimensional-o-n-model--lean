module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Profile

/-! Choose the spectral height once, for both the signed calibration and the signed recovery. -/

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
open Planar.Recovery.Letter

variable {G : Reference.Source} {X Y : Sphere.Row}
    {ψ : RealTest} {ν : Collision.State}

theorem signed_synchronized_height (s : Spectrum Q Δ)
    (ha : Sample ν (normalizedKernel Q)) (hf : Full (normalizedKernel Q) Δ)
    (hg : Reference.Generates G (normalizedLaw Q))
    (hψ : Pack.Probe (normalizedLaw Q) ψ) (hr : ReferenceLower (normalizedLaw Q) Δ ψ)
    (e : Tag.Gain) : Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.SignedSynchronized Q Δ ψ e := by
  obtain ⟨w,hw,he⟩ := Network.Height.band_eq s.system Δ
  obtain ⟨ζ,hζ,hζ'⟩ := exists_between (lt_min hw (sub_pos.mpr s.small))
  have hp : Δ < Δ+ζ := lt_add_of_pos_right _ hζ
  have hD : Δ+ζ < Δ+w := by linarith only [(lt_min_iff.mp hζ').1]
  have hp' : Δ+ζ ≤ 1 := by linarith only [(lt_min_iff.mp hζ').2]
  let h := Sphere.magnetic_cell hψ
  let _ := s.system.finite (Δ+ζ)
  let c := size (normalizedKernel Q) Δ (Δ+ζ) h / 2
  have hb := size_pos (base s) hg hψ hr s.positive hp
  have hc : 0 < c := half_pos hb
  have hC : 0 < fourth (normalizedLaw Q) ψ + 1 :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ => by positivity) one_pos
  obtain ⟨ξ₀,h₀,ht⟩ := threshold hc hC
  refine ⟨ξ₀,h₀,fun ξ hξ => ?_⟩
  let a := (e.val*ξ*(c/2))^2
  have han : 0 < a := pow_pos (mul_pos (mul_pos e.pos hξ.1) (half_pos hc)) _
  refine ⟨ζ,hζ,hp',a/16,by positivity,a⁻¹,by positivity,?_,?_,?_⟩
  · intro A _ ρ U hU I l _ _ P δ hA
    have hu := signed_reference s ha hf hA hp hD (he _ hp.le hD.le)
      (he _ (hp.trans hD).le le_rfl) h (half_lt_self hb)
    filter_upwards [hu] with i hi
    obtain ⟨K,H,v,hv,ho,hd,hd',hb',h₄⟩ := hi
    have hm := magnitude v hv hU h hc hξ.1 (ht ξ hξ) h₄ hb'
    exact ⟨positive v hv,signed_profile (s.positive.trans hp).le hd' han (hU.signal h)
      (signed_signal_color (ho := ho) hU h) hm ρ⟩
  · intro A _ ρ U hU I l _ _ P δ hA
    have hu := signed_reference s ha hf hA hp hD (he _ hp.le hD.le)
      (he _ (hp.trans hD).le le_rfl) h (half_lt_self hb)
    filter_upwards [hu,hA.1.eventually_lt_const hp] with i hi hi'
    obtain ⟨K,H,v,hv,ho,hd,hd',hb',h₄⟩ := hi
    have hm (j) : MemLp (spin ψ j) 2 (P i).toMeasure :=
      (memLp_two_iff_integrable_sq (spin_continuous ψ j).aestronglyMeasurable).mpr
        (spin_square v ψ j)
    refine ⟨hi',fun W r hW hr' hE hN =>
      signed_approximate v.covariance ho hr' hW hE hN hm h
        (div_pos (mul_pos e.pos hξ.1) (by norm_num : (0:ℝ) < 4))
        (s.positive.trans hp).le (positive v hv) (b := 2*(e.val*ξ)) ?_⟩
    exact fun _ hV hn => signed_finite_height (s := v) (hg := hv) hU h ho (s.positive.trans hp).le
      hd' hc hξ.1 (ht ξ hξ) h₄ hb' hV hn
  · refine ⟨e.val*ξ/4,div_pos (mul_pos e.pos hξ.1) (by norm_num),
      2*(e.val*ξ),mul_pos (by norm_num) (mul_pos e.pos hξ.1),?_⟩
    intro A _ ρ U hU I l _ _ P δ hA
    have hu := signed_reference s ha hf hA hp hD (he _ hp.le hD.le)
      (he _ (hp.trans hD).le le_rfl) h (half_lt_self hb)
    filter_upwards [hu] with i hi
    obtain ⟨K,H,v,hv,ho,hd,hd',hb',h₄⟩ := hi
    exact fun _ hV hn => signed_finite_height (s := v) (hg := hv) hU h ho (s.positive.trans hp).le
      hd' hc hξ.1 (ht ξ hξ) h₄ hb' hV hn

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
