module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Approximation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Spin

/-! A sufficiently small discrepancy from the reference marker fixes the sign of the actual magnetic coefficient. This uses only the one-probe fourth moment. -/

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
    {s : Data Q K Δ} {hg : Reference.Generates G Q} {ho : Interaction.OrthogonalLaw Q}
    [FiniteDimensional ℝ (layer K Δ p)]

variable {ξ τ : ℝ} {e : Tag.Gain}

theorem marker_near (h : Marker e ψ ξ U) (hψ : (Sphere.magnetic ψ).localCell)
    (hc : 0 < c) (hξ : 0 < ξ) (ht : 4*ξ^2*C ≤ (c/2)^2)
    (hC : fourth Q ψ ≤ C) :
    ‖mark s hg p (h.signal hψ 0) - (e.val*ξ) • magnetic s hg p hψ 0‖ ≤ e.val*ξ*(c/2) := by
  have he := e.pos
  rw [magnetic_zero]
  apply le_of_sq_le_sq _ (by positivity)
  refine (mark_error (p := p) s hg h hψ).trans
    ((mul_le_mul_of_nonneg_left hC (by positivity : (0:ℝ) ≤ 4*e.val^2*ξ^4)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (e.val*ξ))]

include s hg in
theorem finite (h : Marker e ψ ξ U) (hψ : (Sphere.magnetic ψ).localCell)
    (hs : Interaction.OrthogonalLaw Q) (hp : 0 ≤ p) (hr : dimK K Δ p ≤ 3)
    (hc : 0 < c) (hξ : 0 < ξ) (ht : 4*ξ^2*C ≤ (c/2)^2)
    (hC : fourth Q ψ ≤ C) (hb : c ≤ size K Δ p hψ)
    (hW : FiniteReadout (bits ρ) W) (hn : Near Q U ((e.val*ξ*(c/2))^2/16) W) :
    ∃ x ∈ Set.Icc (e.val*ξ/4) (2*(e.val*ξ)), ∀ j, Across Q p (error ψ W x j) := by
  let v := magnetic s hg p hψ
  have he := e.pos
  have hv : c ≤ ‖v 0‖ := by unfold v; rw [magnetic_zero]; exact hb
  choose Y hy using fun j => Response.Block.marks (show Letter.Packet.Field.Transfer.Windowed W from hW.1) j
  obtain ⟨x,hx⟩ := Color.proportional hp hr
    (mark_color (s := s) (hg := hg) (ho := hs) (p := p) hW hy)
    (magnetic_color hψ) (fun j => mark_mem _) (fun j => (layer K Δ p).starProjection_apply_mem _)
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
  have hj := magnetic_high hp (hy j) hψ (hx j)
  have heq : error ψ W x j = (Sphere.remainder (Y j) (spinRow ψ j) x).apply := by
    funext ω
    rw [Sphere.remainder_apply,← (hy j).2]
    rfl
  rw [heq]
  exact Across.of_high s.covariance (positive s hg)
    ((hy j).1.join (spin_local hψ j) _ _)
    (((Response.Block.second (hy j) Q).1).join (spin_square s ψ j) _ _) hp hj

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
