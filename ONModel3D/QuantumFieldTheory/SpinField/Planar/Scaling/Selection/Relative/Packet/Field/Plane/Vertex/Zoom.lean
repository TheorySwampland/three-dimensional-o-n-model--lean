module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Kelvin
import Mathlib.Tactic.Linarith

/-! A translated and rescaled Kelvin word has the original
physical norm. Testing the cubic response on this word gives the
sixth power of the distance times the original point insertion. -/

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

open QFTInfra.Foundation (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow flow_symm)
open Annulus.Symmetry.Physical.Translation (Represents dense shift test_pair)
local notation "G" => magneticExtension (normalizedKernel Q)
variable (h : Joint Q) {z : space Q Δ} {r R : Spacing}

open QFTInfra.CFT (inversion)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_image placeTest_apply kelvin kelvin_acts)
open Stress.Shear.Net.Window (raw unitTest unit_apply unit_support unplace Interior)
open Current.Lattice.Unique (Within)
open Recovery.Layer.Match.Sphere (rev)

variable {x : Point 2} {a : Block}

def spread (x : Point 2) (hx : x ≠ 0) : Spacing :=
  ⟨radius x ^ 2,sq_pos_of_pos (Geometry.radius_pos hx)⟩

def zoom (Δ : ℝ) (x : Point 2) (hx : x ≠ 0) (a : Block) :=
  (image Δ x a).place Δ (spread x hx) x

theorem place_shift (x : Point 2) (r : Spacing) (F : Radial.Ambient Q) :
    place s x r F = shift s x (place s 0 r F) := by
  apply Lp.ext
  have hm := Annulus.move_preserving s.normalized x
  refine (Lp.coeFn_compMeasurePreserving _ (preserving s x r)).trans ?_
  refine Filter.EventuallyEq.trans ?_ ((Lp.coeFn_compMeasurePreserving _ hm).trans
    (hm.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving _ (preserving s 0 r)))).symm
  exact .of_forall fun ω => by simp only [Function.comp_apply,affine,Annulus.move_zero]

theorem image_norm (ha : Within (remote x unit) a) :
    ‖raw s.regular.products (image Δ x a)‖ = ‖raw s.regular.products a‖ := by
  have hh := center_good (Δ := Δ) ha
  have he : place s x unit (raw s.regular.products (center Δ unit x a)) =
      raw s.regular.products a := by
    rw [place_raw,center,unplace]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← he,LinearIsometry.norm_map,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  exact Shear.Net.Window.invert_inner _ s.normalized hh hh

theorem zoom_norm (hx : x ≠ 0) (ha : Within (remote x unit) a) :
    ‖raw s.regular.products (zoom Δ x hx a)‖ = ‖raw s.regular.products a‖ := by
  rw [zoom,← place_raw s,LinearIsometry.norm_map,image_norm s ha]

theorem response_move (hz : Eigen G Δ 3 z) (hp : Lowest z)
    {F : Radial.Ambient Q} (u : Point 2) (hF : F ∈ Radial.interior Q 0 r)
    (hR : shift s u F ∈ Radial.interior Q 0 R) :
    response s h z R (shift s u F) = response s h z r F := by
  let T : Spacing := ⟨r.val + radius u,add_pos_of_pos_of_nonneg r.property (Real.sqrt_nonneg _)⟩
  have hu : r.val + Critical.Interaction.radius u ≤ T.val := le_rfl
  have ht : r.val ≤ T.val := Annulus.Symmetry.Physical.Translation.radius_le hu
  rw [response_agrees s h hz (shifted_chamber s hu hF) hR,response_shift s h hp hu hF,
    response_grow s h hz ht hF]

theorem zoom_pair (hz : Eigen G Δ 3 z) (hp : Lowest z)
    (hx : x ≠ 0) (ha : Within (remote x unit) a)
    (hR : raw s.regular.products (zoom Δ x hx a) ∈ Radial.interior Q 0 R) :
    radius x ^ 6 * ⟪insertion s h z x unit,raw s.regular.products a⟫ =
      response s h z R (raw s.regular.products (zoom Δ x hx a)) := by
  have hi := image_inside s ha
  have he : raw s.regular.products (zoom Δ x hx a) =
      shift s x (place s 0 (spread x hx) (raw s.regular.products (image Δ x a))) := by
    rw [← place_shift,place_raw]
    rfl
  rw [he] at hR
  rw [inversion_pair s h z ha,he,response_move s h hz hp x (scaled_chamber s _ _ hi) hR,
    response_scale]
  exact congrArg (· * response s h z (rev unit) (raw s.regular.products (image Δ x a)))
    (show radius x ^ 6 = (radius x ^ 2)^3 by rw [← pow_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
