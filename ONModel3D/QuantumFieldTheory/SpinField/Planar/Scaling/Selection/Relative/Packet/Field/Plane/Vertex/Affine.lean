module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Shared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local

/-! Place the unit ball at an arbitrary center and radius in the
same magnetic field. The isometry acts on unbounded tests as well
as on the polynomial windows. -/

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

open Thermal.Bond.Single (field preserves reciprocalScale)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_apply)
open Stress.Shear.Net.Window (raw)
open Recovery.Strong.Magnetic (evaluate)
open Annulus (move move_preserving)

def affine (Δ : ℝ) (x : Point 2) (r : Spacing) := field Δ r ∘ move x

include s in
theorem preserving (x : Point 2) (r : Spacing) :
    MeasurePreserving (affine Δ x r) (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure :=
  (preserves (scales s) r).comp (move_preserving s.normalized x)

def place (x : Point 2) (r : Spacing) : Radial.Ambient Q →ₗᵢ[ℝ] Radial.Ambient Q :=
  Projection.pull (preserving s x r)

theorem place_raw (x : Point 2) (r : Spacing) (a : Block) :
    place s x r (raw s.regular.products a) = raw s.regular.products (a.place Δ r x) := by
  have hp := preserving s x r
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hp).trans ?_
  refine (hp.quasiMeasurePreserving.ae_eq_comp (Shear.Net.Law.product_ae s.regular.products
    a.tests)).trans ?_
  filter_upwards [Shear.Net.Law.product_ae s.regular.products (a.place Δ r x).tests] with ω hω
  refine Eq.trans ?_ hω.symm
  refine Finset.prod_congr rfl fun i _ => ?_
  change r.val ^ (Δ-3) * ω (SchwartzMap.compSubConstCLM ℝ x (Dilation.pull (reciprocalScale r)
    (componentTest (N := 2) (a.l i) (a.f i)))) =
    ω (componentTest (N := 2) (a.l i) (placeTest Δ r x (a.f i)))
  rw [← smul_eq_mul,← map_smul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro y
  change r.val ^ (Δ-3) • (a.f i (r.val⁻¹ • (y-x)) • EuclideanSpace.single (a.l i) (1:ℝ)) =
    placeTest Δ r x (a.f i) y • EuclideanSpace.single (a.l i) (1:ℝ)
  rw [placeTest_apply,smul_smul]
  rfl

theorem place_inside (x : Point 2) (r : Spacing) (a : Atom) :
    place s x r (inside s unit a).val = Shear.Net.Window.placed s.regular.products Δ x r a := by
  change place s x r (raw s.regular.products (a.val.place Δ unit 0)) = _
  rw [show a.val.place Δ unit 0 = a.val from Block.place_id _ _,place_raw]
  rfl

theorem place_outside (x : Point 2) (r : Spacing) (a : Atom) :
    place s x r (outside s unit a).val = reflected s.regular.products Δ x r a := by
  change place s x r (raw s.regular.products ((a.val.invert Δ).place Δ unit 0)) = _
  rw [show (a.val.invert Δ).place Δ unit 0 = _ from Block.place_id (a.val.invert Δ) _,place_raw]
  rfl

theorem affine_info (Δ : ℝ) (x : Point 2) (r : Spacing) {U V : Set (Point 2)}
    (hu : ∀ y, r.val⁻¹ • (y-x) ∈ U → y ∈ V) :
    @Measurable (Field 2) (Field 2) (info V) (info U) (affine Δ x r) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info V
  refine Measurable.of_eval fun f => ?_
  let e := (Homeomorph.subRight x).trans (Dilation.space (reciprocalScale r)).toHomeomorph
  let g := SchwartzMap.compSubConstCLM ℝ x (Dilation.pull (reciprocalScale r) f.val)
  have hc : HasCompactSupport ⇑g := f.property.1.comp_homeomorph e
  have hs : tsupport ⇑g ⊆ V :=
    fun y hy => hu y (f.property.2 (tsupport_comp_subset_preimage ⇑f.val e.continuous hy))
  exact measurable_const.mul (evaluate hc hs)

theorem chamber_place (x : Point 2) (r : Spacing) {F : Radial.Ambient Q}
    (hF : F ∈ Radial.interior Q 0 unit) :
    place s x r F ∈ Radial.interior Q x r := by
  apply (chamber_mem s ..).mpr
  refine Projection.pull_read (preserving s x r) (affine_info Δ x r ?_) ((chamber_mem s ..).mp hF)
  intro y hy
  change radius (r.val⁻¹ • (y-x) - 0) < 1 at hy
  rw [sub_zero,Geometry.interaction_radius,Geometry.radius_smul (inv_pos.mpr r.property).le,
    ← div_eq_inv_mul,div_lt_iff₀ r.property,one_mul] at hy
  exact hy

theorem remote_place (x : Point 2) (r : Spacing) {F : Radial.Ambient Q}
    (hF : F ∈ Radial.exterior s 0 unit) :
    place s x r F ∈ Radial.exterior s x r := by
  apply (remote_mem s ..).mpr
  refine Projection.pull_read (preserving s x r) (affine_info Δ x r ?_) ((remote_mem s ..).mp hF)
  intro y hy
  change 1 < radius (r.val⁻¹ • (y-x) - 0) at hy
  rw [sub_zero,Geometry.interaction_radius,Geometry.radius_smul (inv_pos.mpr r.property).le,
    ← div_eq_inv_mul,lt_div_iff₀ r.property,one_mul] at hy
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
