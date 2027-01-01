module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Height.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Row

/-! Keep the high row for every finite reader on a signed moving law. -/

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
open Reference StatisticalMechanics
open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)
open Meet.Restart (shift preserving)
open UniqueCFT.Report (Law)
open Response.Block (Marks High)
open Letter.Packet.Field.Annulus.Symmetry (Internal)
open Meet.Restart.Tagged
open Low (layer)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A] {W U : Reader (A × Tag.Bits)} {ψ : RealTest}
    {p r c C a b : ℝ} {j : Fin 2} {ρ : Group3 →* Equiv.Perm A}
    {s : Data Q K Δ} {hg : Reference.Generates G Q} {ho : SignedLaw Q}
    [FiniteDimensional ℝ (layer K Δ p)]

variable {ξ τ : ℝ} {e : Tag.Gain}

include s hg in
theorem signed_finite_height (h : Marker e ψ ξ U) (hψ : (Sphere.magnetic ψ).localCell)
    (hs : SignedLaw Q) (hp : 0 ≤ p) (hr : dimK K Δ p ≤ 3)
    (hc : 0 < c) (hξ : 0 < ξ) (ht : 4*ξ^2*C ≤ (c/2)^2)
    (hC : fourth Q ψ ≤ C) (hb : c ≤ size K Δ p hψ)
    (hW : FiniteReadout (bits ρ) W) (hn : Near Q U ((e.val*ξ*(c/2))^2/16) W) :
    Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Height Q Δ ψ W p (e.val*ξ/4) (2*(e.val*ξ)) := by
  let v := magnetic s hg p hψ
  have he := e.pos
  have hv : c ≤ ‖v 0‖ := by unfold v; rw [magnetic_zero]; exact hb
  choose Y hy using fun j => Response.Block.marks (show Letter.Packet.Field.Transfer.Windowed W from hW.1) j
  obtain ⟨x,hx⟩ := SignedColor.proportional hp hr
    (signed_mark_color (s := s) (hg := hg) (ho := hs) (p := p) hW hy)
    (signed_magnetic_color hψ) (fun j => mark_mem _) (fun j => (layer K Δ p).starProjection_apply_mem _)
    (hc.trans_le hv)
  have ha : ‖mark s hg p (hy 0) - mark s hg p (h.signal hψ 0)‖ ≤ e.val*ξ*c/4 := by
    have hh := (mark_bound (s := s) (hg := hg) (p := p) (hy 0) (h.signal hψ 0) 1).trans
      (Response.Block.close hn (hy 0) (h.signal hψ 0))
    rw [one_smul] at hh
    exact le_of_sq_le_sq (hh.trans_eq (by ring)) (by positivity)
  have hb' := marker_near (s := s) (hg := hg) (p := p) h hψ hc hξ ht hC
  have hl := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ha hb')
  rw [hx,← sub_smul,norm_smul,Real.norm_eq_abs] at hl
  have hd : |x-e.val*ξ| ≤ 3*(e.val*ξ)/4 := by
    refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hv
      (abs_nonneg _)).trans (hl.trans_eq ?_)) hc
    ring
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  refine ⟨x,⟨by linarith only [h₁],by linarith only [h₂,mul_pos he hξ]⟩,fun j => ?_⟩
  exact ⟨Y j,hy j,magnetic_high hp (hy j) hψ (hx j)⟩

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
