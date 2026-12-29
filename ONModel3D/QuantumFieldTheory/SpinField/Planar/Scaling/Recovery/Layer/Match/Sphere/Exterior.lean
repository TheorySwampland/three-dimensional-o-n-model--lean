module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! In cell coordinates the second operand of the radial form
lies beyond the inverse squared scale. Its ordinary second moment
is exactly that of the original readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row

open Critical Critical.Interaction
open QFTInfra.Foundation (Point)
open Stress.Multiple.Expansion.Window (placeTest_support width kelvin_acts)
open Stress.Geometry (interaction_radius radius_smul)
open Stress (ConformalLaw)
open Scaling.Collision.Ring (radius_le_two_norm)

def remote (X : Row) (Δ : ℝ) (s : Spacing) :=
  (((X.anchor Δ).shrink Δ (width s s)).invert Δ).restore Δ

variable {μ : FieldLaw 2} {Δ : ℝ} {X Y : Row} {s : Spacing}

theorem localCell.remote_compact (hx : X.localCell) (Δ : ℝ) (s : Spacing) :
    (X.remote Δ s).compact :=
  ((((hx.inside Δ).good.shrink Δ (width s s)).invert Δ).compact).restore Δ

theorem square.remote (hs : X.square μ) (hc : ConformalLaw μ Δ) (hx : X.localCell)
    (s : Spacing) : (X.remote Δ s).square μ := by
  have hg := (hx.inside Δ).good.shrink Δ (width s s)
  have ht := (hs.anchor hc hx.1).move hc (hx.1.anchor Δ) (width s s) 0
  exact (ht.invert hc hg).restore hc (hg.invert Δ).compact

theorem localCell.remote_region (hx : X.localCell) (Δ : ℝ) (hs : s.val ≤ 1) (i : X.index)
    {x : Point 2} (h : x ∈ tsupport ⇑((X.remote Δ s).test i)) :
    (s.val^2)⁻¹ ≤ ‖x‖ := by
  have hg := (hx.inside Δ).good.shrink Δ (width s s)
  have hk := (hg.invert Δ).compact
  obtain ⟨y,hy,he⟩ := placeTest_support Δ unit (-corner) (hk.move Δ (rev quarter) 0 i) h
  change (1:ℝ) • y + -corner = x at he
  rw [one_smul,← sub_eq_add_neg] at he
  have hn := norm_sub_le x (-corner)
  rw [← he,sub_neg_eq_add,sub_add_cancel,norm_neg,norm_corner] at hn
  rw [he] at hn
  obtain ⟨z,hz,rfl⟩ := scale_support Δ (rev quarter) (hk i) hy
  rw [norm_smul,Real.norm_of_nonneg (rev quarter).property.le,
    show (rev quarter).val = 4 by norm_num [rev,quarter]] at hn
  obtain ⟨u,hu,rfl⟩ := (kelvin_acts Δ).support (hg i) hz
  have hi : radius (UniqueCFT.Kelvin.inv u) = (radius u)⁻¹ :=
    UniqueCFT.Kelvin.radius_inv ((hg i).nonzero hu)
  have hr : radius u ≤ s.val^2 := by
    obtain ⟨v,hv,rfl⟩ := scale_support Δ (width s s) (hx.1.anchor Δ i) hu
    rw [interaction_radius,radius_smul (width s s).property.le,← interaction_radius]
    exact (mul_le_of_le_one_right (width s s).property.le
      (((hx.inside Δ) i).2 v hv).le).trans_eq (sq _).symm
  have hl := one_le_inv₀ (sq_pos_of_pos s.property) |>.mpr (pow_le_one₀ s.property.le hs)
  have hb := (one_div_le_one_div_of_le (Scaling.Collision.radius_pos
    ((hg i).nonzero hu)) hr)
  rw [one_div,one_div] at hb
  linarith only [hn,hl,hb,hi,radius_le_two_norm (UniqueCFT.Kelvin.inv u)]

theorem pair_remote (hc : ConformalLaw μ Δ) (hx : X.localCell) (s : Spacing) :
    pair μ (X.remote Δ s) (X.remote Δ s) = pair μ X X := by
  have hg := (hx.inside Δ).good.shrink Δ (width s s)
  rw [remote,pair_restore hc (hg.invert Δ).compact (hg.invert Δ).compact,
    ← pair_invert hc hg hg,shrink_pair hc (hx.1.anchor Δ),pair_anchor hc hx.1 hx.1]

theorem form_anchor (hc : ConformalLaw μ Δ) (hx : X.compact) (hy : Y.localCell)
    (s : Spacing) : form μ Δ s (X.anchor Δ) (Y.anchor Δ) = pair μ X (Y.remote Δ s) := by
  have hg := (hy.inside Δ).good.shrink Δ (width s s)
  rw [form_unfold hc (hx.anchor Δ) (hy.inside Δ).good,
    ← pair_restore hc (hx.anchor Δ) (hg.invert Δ).compact,restore_anchor]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Row
end
