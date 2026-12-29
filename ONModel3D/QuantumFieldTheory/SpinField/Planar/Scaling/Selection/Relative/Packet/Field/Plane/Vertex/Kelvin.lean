module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local

/-! Re-express a raw exterior test by Kelvin inversion about
the insertion point. Unit normalization of the test is retained
until the final rescaling of its response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open Critical.Interaction (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow flow_symm)
open Annulus.Symmetry.Physical.Translation (Represents dense shift test_pair)
local notation "G" => magneticExtension (normalizedKernel Q)
variable (h : Joint Q) {z : space Q Δ} {r R : Spacing}

open Stress.Multiple.Expansion.Window (Block placeTest placeTest_image kelvin kelvin_acts)
open Stress.Shear.Net.Window (raw unitTest unit_apply unit_compact unit_support unplace Interior)
open Recovery.Layer.Match.Sphere (rev kelvin_scale)
open Current.Lattice.Unique (Within)

def center (Δ : ℝ) (r : Spacing) (x : Point 2) (a : Block) :=
  a.map (unitTest Δ r x)

def image (Δ : ℝ) (x : Point 2) (a : Block) := (center Δ unit x a).invert Δ

variable {x : Point 2} {a : Block}

theorem center_gap (ha : Within (remote x r) a) (i : Fin a.n)
    {u : Point 2} (hu : u ∈ tsupport ⇑((center Δ r x a).f i)) : 1 < radius u := by
  have he := (ha i).2 (unit_support Δ r x (a.f i) hu)
  change r.val < radius (r.val • u + x - x) at he
  rw [add_sub_cancel_right,Geometry.interaction_radius,Geometry.radius_smul r.property.le] at he
  exact (lt_mul_iff_one_lt_right r.property).mp he

theorem center_good (ha : Within (remote x r) a) : (center Δ r x a).good := by
  intro i
  refine ⟨unit_compact Δ r x (ha i).1,fun hu => ?_⟩
  have he := center_gap (Δ := Δ) ha i hu
  norm_num [radius] at he

theorem centered_inside (ha : Within (remote x r) a) :
    Interior ((center Δ r x a).invert Δ) := by
  have hg := center_good (Δ := Δ) ha
  refine ⟨hg.invert Δ,fun i u hu => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (kelvin_acts Δ).support (hg i) hu
  change radius (QFTInfra.CFT.inversion y) < 1
  rw [Geometry.interaction_radius,Insertion.Radial.inv_radius ((hg i).nonzero hy)]
  exact inv_lt_one_of_one_lt₀ (center_gap ha i hy)

theorem unit_center (Δ : ℝ) (r : Spacing) (x : Point 2) (f : RealTest) :
    unitTest Δ unit x f = placeTest Δ r 0 (unitTest Δ r x f) := by
  apply SchwartzMap.ext
  intro z
  obtain ⟨u,rfl⟩ := (Dilation.space r).surjective z
  change unitTest Δ unit x f (r.val • u) = placeTest Δ r 0 (unitTest Δ r x f) (r.val • u)
  rw [unit_apply,← add_zero (r.val • u),placeTest_image,unit_apply,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos r.property _).ne']
  simp only [unit,Real.one_rpow,inv_one,one_mul,one_smul,add_zero]

theorem unscale (ha : Within (remote x r) a) :
    image Δ x a = ((center Δ r x a).invert Δ).place Δ (rev r) 0 := by
  have he : kelvin Δ ∘ (unitTest Δ unit x ∘ a.f) =
      placeTest Δ (rev r) 0 ∘ (kelvin Δ ∘ (unitTest Δ r x ∘ a.f)) := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,unit_center Δ r x]
    exact kelvin_scale Δ r (center_good (Δ := Δ) ha i)
  simp only [image,center,Block.invert,Block.place,Block.map,he]

theorem focus (z : space Q Δ) (ha : Within (remote x r) a) :
    ⟪insertion s h z x r,raw s.regular.products a⟫ =
      (r.val^3)⁻¹ * response s h z unit
        (raw s.regular.products ((center Δ r x a).invert Δ)) := by
  let b : Atom := ⟨_,centered_inside (Δ := Δ) ha⟩
  have he : place s x r (outside s unit b).val = raw s.regular.products a := by
    rw [place_outside,reflected]
    change raw _ ((((center Δ r x a).invert Δ).invert Δ).place Δ r x) = _
    rw [Block.invert_twice (center_good ha)]
    exact congrArg (raw s.regular.products) (unplace Δ r x a)
  have hi : (inside s unit b).val =
      raw s.regular.products ((center Δ r x a).invert Δ) :=
    congrArg (raw s.regular.products) (Block.place_id b.val Δ)
  rw [← he,← hi,response_local,read_inside,insertion,real_inner_smul_left]
  change (r.val^3)⁻¹ * ⟪place s x r (realize s h z),place s x r (outside s unit b).val⟫ =
    (r.val^3)⁻¹ * ((1:ℝ)^3 * ⟪z,atom Q Δ b⟫)
  rw [LinearIsometry.inner_map_map,realize_outer,read_outside,one_pow,one_mul]

theorem inversion_pair (z : space Q Δ) (ha : Within (remote x r) a) :
    ⟪insertion s h z x r,raw s.regular.products a⟫ =
      response s h z (rev r) (raw s.regular.products (image Δ x a)) := by
  have he : Dilation.mesh (rev r) unit = rev r := Subtype.ext (mul_one _)
  rw [focus s h z ha,unscale ha,← place_raw s]
  have ht := response_scale s h z (rev r) unit
    (raw s.regular.products ((center Δ r x a).invert Δ))
  rw [he] at ht
  rw [ht]
  change _ = (r.val⁻¹)^3 * _
  rw [inv_pow]

theorem image_inside (ha : Within (remote x r) a) :
    raw s.regular.products (image Δ x a) ∈ Radial.interior Q 0 (rev r) := by
  let b : Atom := ⟨_,centered_inside (Δ := Δ) ha⟩
  have he : (inside s unit b).val =
      raw s.regular.products ((center Δ r x a).invert Δ) :=
    congrArg (raw s.regular.products) (Block.place_id b.val Δ)
  rw [unscale ha,← place_raw s,← he]
  exact chamber_place s 0 (rev r) (inside s unit b).property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
