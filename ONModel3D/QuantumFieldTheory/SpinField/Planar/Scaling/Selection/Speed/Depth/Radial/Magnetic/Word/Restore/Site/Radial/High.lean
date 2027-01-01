module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Radial.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A spectral gap on the anchored row yields the full separated L² estimate
for a tag at arbitrary physical scale, uniformly over nearby annulus centers. -/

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

open Stress Shear.Net
open Critical.Interaction (Kernel radius)
open Spherical Spherical.Cell
open Stress.Multiple.Expansion.Window (placeTest_support)
open Stress.Geometry (radius_smul interaction_radius)
open Uniqueness.Rank.Radial.Wall.Read (atom)
open scoped RealInnerProductSpace

variable {K : Kernel 2} {G : Reference.Source} {X : Sphere.Row}
    (s : Data μ K δ) (hg : Reference.Generates G μ)

open Response.Block (High)

variable {p B : ℝ}

include s hg in
theorem high_dual (hx : X.localCell) (h : Second μ.toMeasure X.apply B)
    (hB : 0 ≤ B) (hp : High μ δ p X)
    (hr : 64*r.val ≤ R) (hy : 8*radius (x-y) ≤ R) :
    Dual μ y R (X.apply ∘ affine δ x r) ((32*r.val/R)^p * B) := by
  have hR : 0 < R := lt_of_lt_of_le (mul_pos (by norm_num) r.property) hr
  let t : Spacing := ⟨32*r.val/R,div_pos (mul_pos (by norm_num) r.property) hR⟩
  let a : Spacing := ⟨R/8,div_pos hR (by norm_num)⟩
  have ht : t.val ≤ 1 := (div_le_one hR).mpr (by linarith only [hr,show 0 < r.val from r.property])
  have ha : a.val * t.val = 4*r.val := by
    change R/8 * (32*r.val/R) = _
    field_simp
    ring
  have hs : X.square μ := h.1.integrable_sq
  have hs' := (hs.anchor s.covariance hx.1).move s.covariance (hx.1.anchor δ) t 0
  have hm : Sphere.Row.pair μ X X ≤ B^2 := by
    simpa only [Sphere.Row.pair,sq] using h.2
  rw [← move_apply,← reanchor X δ x r a t ha]
  refine reflected_dual s hg ((hx.inside δ).shrink δ ht) hs' (center_clear hr hy)
    (mul_nonneg (Real.rpow_nonneg t.property.le p) hB) ?_
  refine (hp t ht).trans ?_
  change t.val^(2*p)*_ ≤ (t.val^p*B)^2
  rw [mul_pow,← Real.rpow_mul_natCast t.property.le p 2,Nat.cast_ofNat,mul_comm p]
  exact mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg t.property.le _)

include s hg in
theorem high_second (hx : X.localCell) (h : Second μ.toMeasure X.apply B)
    (hB : 0 ≤ B) (hp : High μ δ p X)
    (hr : 64*r.val ≤ R) (hy : 8*radius (x-y) ≤ R) :
    Second μ.toMeasure (shadow μ (X.apply ∘ affine δ x r) y R) ((32*r.val/R)^p * B) := by
  have hR : 0 < R := lt_of_lt_of_le (mul_pos (by norm_num) r.property) hr
  exact (high_dual s hg hx h hB hp hr hy).second
    (h.1.comp_measurePreserving (preserving s.covariance x r))
    (mul_nonneg (Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) r.property.le)
      hR.le) _) hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
