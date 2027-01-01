module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Radial.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Vector

/-! Move the interior vector to any center and scale, preserving every
radial pairing. The ambient exterior norm then controls the annular record. -/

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

theorem moved_inside (hx : X.inside) (h : (X.move δ r x).square μ)
    (hg : Reference.Generates G μ) : record h ∈ Inner μ x r := by
  let U := {z : Point 2 | radius (z-x) < r.val}
  refine region_le (products hg) (U := U) x r (fun _ hz => hz)
    (support_lp hg (mem h) (local_record (hx.good.compact.move δ r x) ?_))
  intro i w hw
  obtain ⟨z,hz,rfl⟩ := placeTest_support δ r x (hx i).1.1 hw
  change radius (r.val • z + x - x) < r.val
  rw [add_sub_cancel_right,interaction_radius,radius_smul r.property.le,← interaction_radius]
  exact (mul_lt_iff_lt_one_right r.property).mpr ((hx i).2 _ hz)

theorem moved_read (hx : X.inside) (hs : X.square μ) (h : (X.move δ r x).square μ) :
    inward s x r ⟨record h,moved_inside hx h hg⟩ = Spherical.Cell.read s hg hx hs := by
  apply equal_of_reads s.conformal
  intro w
  let a := atom w
  rw [read_word,← inward_inner]
  have ha : (word a.val).good := a.property.1
  refine (inner_ae (record_ae h)
    (Law.product_ae s.products ((a.val.invert δ).place δ r x).tests)).trans ?_
  exact (Sphere.Row.pair_move s.covariance hx.good.compact (ha.invert δ).compact r x).symm

theorem moved_dual (hx : X.inside) (hs : X.square μ)
    (he : ∀ z ∈ band y R, r.val < radius (z-x)) :
    Dual μ y R (X.move δ r x).apply ‖Spherical.Cell.read s hg hx hs‖ := by
  intro g hm h
  have hv := hs.move s.covariance hx.good.compact r x
  let F : Outer s x r := ⟨h.toLp g,Current.Lattice.Unique.regionSpace_le_outer s.products δ
    (U := band y R) x r he (support_lp hg h hm)⟩
  rw [← Meet.Calibration.inner_eq (mem hv) h]
  have hp := Spherical.pairing s x r ⟨record hv,moved_inside hx hv hg⟩ F
  rw [moved_read s hg hx hs hv] at hp
  exact (congrArg abs hp).trans_le ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (outward_norm s x r F) (norm_nonneg _)))

include s hg in
theorem reflected_dual (hx : X.inside) (hs : X.square μ)
    (he : ∀ z ∈ band y R, r.val < radius (z-x))
    (hC : 0 ≤ C) (hX : Sphere.Row.pair μ X (X.invert δ) ≤ C^2) :
    Dual μ y R (X.move δ r x).apply C := by
  rw [reflected_norm s hg hx hs] at hX
  exact (moved_dual s hg hx hs he).enlarge (le_of_sq_le_sq hX hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
