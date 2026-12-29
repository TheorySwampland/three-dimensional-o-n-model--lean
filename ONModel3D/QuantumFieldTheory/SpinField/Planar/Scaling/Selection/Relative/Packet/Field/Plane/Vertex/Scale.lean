module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Response

/-! Scaling a test and its enclosing aperture together scales
the response by exactly the third power. -/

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

open Thermal.Bond.Single (field field_mul)
open Annulus (move_zero move_info)

theorem compose_scale (a b : Spacing) (F : Radial.Ambient Q) :
    place s 0 a (place s 0 b F) = place s 0 (Dilation.mesh a b) F := by
  have he (ω : Field 2) : affine Δ 0 b (affine Δ 0 a ω) =
      affine Δ 0 (Dilation.mesh a b) ω := by
    simp only [affine,Function.comp_apply,move_zero]
    have hw : Dilation.mesh a b = Dilation.mesh b a := Subtype.ext (mul_comm ..)
    rw [hw,field_mul]
  apply Lp.ext
  refine ((Lp.coeFn_compMeasurePreserving _ (preserving s 0 a)).trans
    ((preserving s 0 a).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving _ (preserving s 0 b)))).trans ?_
  refine Filter.EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving _ (preserving s 0 (Dilation.mesh a b))).symm
  exact .of_forall fun ω => congrArg F (he ω)

theorem response_scale (z : space Q Δ) (a b : Spacing) (F : Radial.Ambient Q) :
    response s h z (Dilation.mesh a b) (place s 0 a F) =
      a.val^3 * response s h z b F := by
  change (a.val*b.val)^3 * ⟪place s 0 (Dilation.mesh a b) (realize s h z),place s 0 a F⟫ =
    a.val^3 * (b.val^3 * ⟪place s 0 b (realize s h z),F⟫)
  rw [← compose_scale,LinearIsometry.inner_map_map,mul_pow,mul_assoc]

theorem shifted_chamber {F : Radial.Ambient Q} {u : Point 2}
    (hu : r.val + radius u ≤ R.val) (hF : F ∈ Radial.interior Q 0 r) :
    shift s u F ∈ Radial.interior Q 0 R := by
  apply (chamber_mem s ..).mpr
  refine Projection.pull_read (Annulus.move_preserving s.normalized u) (move_info _ ?_)
    ((chamber_mem s ..).mp hF)
  intro y hy
  simp only [chamber,Set.mem_ofPred_eq,sub_zero] at hy ⊢
  exact Annulus.Symmetry.Physical.Translation.offset_inside hu hy

theorem scaled_chamber {F : Radial.Ambient Q} (a b : Spacing)
    (hF : F ∈ Radial.interior Q 0 b) :
    place s 0 a F ∈ Radial.interior Q 0 (Dilation.mesh a b) := by
  apply (chamber_mem s ..).mpr
  refine Projection.pull_read (preserving s 0 a) (affine_info Δ 0 a ?_) ((chamber_mem s ..).mp hF)
  intro y hy
  change radius (a.val⁻¹ • (y-0) - 0) < b.val at hy
  rw [sub_zero,Geometry.interaction_radius,Geometry.radius_smul (inv_pos.mpr a.property).le,
    ← div_eq_inv_mul,div_lt_iff₀ a.property,mul_comm] at hy
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
