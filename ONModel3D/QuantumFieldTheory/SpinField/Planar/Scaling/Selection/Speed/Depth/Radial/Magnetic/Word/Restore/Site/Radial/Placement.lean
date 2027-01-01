module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Radial.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Region.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A translated and dilated row is exactly its evaluation on the affine field.
Shift the puncture by a corner before using the reflected power estimate. -/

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

open Thermal.Bond.Single (reciprocalScale)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply width)
open Sphere (corner quarter)
open Network.Diagram (radius_triangle)

theorem move_apply (X : Sphere.Row) (δ : ℝ) (x : Point 2) (r : Spacing) :
    (X.move δ r x).apply = X.apply ∘ affine δ x r := by
  funext ω
  symm
  apply congrArg X.rule
  funext i
  change r.val ^ (δ-3) * ω (SchwartzMap.compSubConstCLM ℝ x (Dilation.pull (reciprocalScale r)
    (componentTest (N := 2) (X.color i) (X.test i)))) =
    ω (componentTest (N := 2) (X.color i) (placeTest δ r x (X.test i)))
  rw [← smul_eq_mul,← map_smul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro y
  change r.val ^ (δ-3) • (X.test i (r.val⁻¹ • (y-x)) • EuclideanSpace.single (X.color i) (1:ℝ)) =
    placeTest δ r x (X.test i) y • EuclideanSpace.single (X.color i) (1:ℝ)
  rw [placeTest_apply,smul_smul]
  rfl

theorem center_clear (hr : 64*r.val ≤ R) (hx : 8*radius (x-y) ≤ R) :
    ∀ z ∈ band y R, R/8 < radius (z-(x-r.val • corner)) := by
  intro z hz
  have hc : radius (r.val • corner) ≤ 2*r.val := by
    refine (Collision.Ring.radius_le_two_norm _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg r.property.le,Sphere.norm_corner,mul_one]
  have ht := radius_triangle z (x-r.val • corner) x
  rw [Network.Diagram.radius_distance_comm (x-r.val • corner) x,sub_sub_cancel] at ht
  have hu := radius_triangle z x y
  simp only [← interaction_radius] at ht hu
  linarith only [hc,ht,hr,hx,hz.1,hu,show 0 < r.val from r.property]

theorem reanchor (X : Sphere.Row) (δ : ℝ) (x : Point 2) (r a t : Spacing)
    (ha : a.val*t.val=4*r.val) :
    ((X.anchor δ).shrink δ t).move δ a (x-r.val • corner) = X.move δ r x := by
  have hv : width (width (width a t) quarter) Sphere.unit = r := by
    apply Subtype.ext
    change a.val*t.val*(1/4)*1 = r.val
    linarith only [ha]
  have hu : (width (width a t) quarter).val = r.val := by
    change a.val*t.val*(1/4) = r.val
    linarith only [ha]
  rw [Sphere.Row.anchor,Sphere.Row.shrink,Sphere.Row.shrink,Sphere.Row.translate,
    Sphere.Row.move_move,smul_zero,zero_add,Sphere.Row.move_move,smul_zero,zero_add,
    Sphere.Row.move_move,hv,hu,add_comm (r.val • corner),sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
