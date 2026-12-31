module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Transport
import Mathlib.Tactic.FieldSimp

/-! The response to an eigenstate of arbitrary real dimension.
Changing the dimension affects the normalization of each sphere,
while the shift and orthogonal actions use the same chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward

open Critical MeasureTheory Filter Stress
open Letter.Packet.Field Letter.Packet.Field.Plane
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow flow_symm spatial)
open Annulus.Symmetry.Physical.Translation (shift)
open Vertex (chart response_read shifted_chamber place realize image)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within)
open Equator.Rigid.Special.Interior (twist)
open Recovery.Layer.Match.Sphere (rev)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Vertex.Joint Q)
    {z : space Q Δ} {r R : Spacing}

local notation "G" => magneticExtension (normalizedKernel Q)

def response (d : ℝ) (z : space Q Δ) (R : Spacing) (F : Radial.Ambient Q) :=
  R.val^d * ⟪chart s h 0 R z,F⟫

theorem response_local (d : ℝ) (z : space Q Δ) (R : Spacing) (F : Radial.interior Q 0 R) :
    response s h d z R F.val = R.val^d * ⟪z,Radial.inward s 0 R F⟫ :=
  congrArg (R.val^d * ·) (response_read s h z R F)

theorem response_grow (hz : Eigen G Δ d z) (hr : r.val ≤ R.val)
    {F : Radial.Ambient Q} (hF : F ∈ Radial.interior Q 0 r) :
    response s h d z R F = response s h d z r F := by
  let t : Spacing := ⟨r.val/R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one R.property).mpr hr⟩
  have he : r.val = R.val*t.val := (mul_div_cancel₀ _ R.property.ne').symm
  let X : Radial.interior Q 0 R := ⟨F,Shear.Net.Law.localSpace_mono _ _ hr hF⟩
  have hX : Radial.inward s 0 R X = flow G Δ t.val (Radial.inward s 0 r ⟨F,hF⟩) :=
    Radial.nested s 0 he ht.2 ⟨F,hF⟩
  rw [response_local s h d z R X,response_local s h d z r ⟨F,hF⟩,hX,
    ← flow_symm s.geometry.conformal s.geometry.bounded ht,hz _ ht,
    real_inner_smul_left,← mul_assoc,← Real.mul_rpow R.property.le t.property.le,← he]

theorem response_agrees (hz : Eigen G Δ d z)
    {F : Radial.Ambient Q} (hr : F ∈ Radial.interior Q 0 r)
    (hR : F ∈ Radial.interior Q 0 R) : response s h d z R F = response s h d z r F := by
  rcases le_total r.val R.val with h₁|h₁
  · exact response_grow s h hz h₁ hr
  exact (response_grow s h hz h₁ hR).symm

theorem same {F F' : Radial.Ambient Q}
    (he : Vertex.response s h z R F = Vertex.response s h z R F') :
    response s h d z R F = response s h d z R F' := by
  rw [Vertex.response_apply,Vertex.response_apply] at he
  exact congrArg (R.val^d * ·) (mul_left_cancel₀ (pow_ne_zero 3 R.property.ne') he)

theorem response_move (hz : Eigen G Δ d z) (hp : Lowest z)
    {F : Radial.Ambient Q} (u : Point 2) (hF : F ∈ Radial.interior Q 0 r)
    (hR : shift s u F ∈ Radial.interior Q 0 R) :
    response s h d z R (shift s u F) = response s h d z r F := by
  let T : Spacing := ⟨r.val + QFTInfra.Foundation.radius u,
    add_pos_of_pos_of_nonneg r.property (Real.sqrt_nonneg _)⟩
  have hu : r.val + Critical.Interaction.radius u ≤ T.val := le_rfl
  have ht : r.val ≤ T.val := Annulus.Symmetry.Physical.Translation.radius_le hu
  rw [response_agrees s h hz (shifted_chamber s hu hF) hR,
    same s h (Vertex.response_shift s h hp hu hF),response_grow s h hz ht hF]

theorem response_scale (d : ℝ) (z : space Q Δ) (a b : Spacing) (F : Radial.Ambient Q) :
    response s h d z (Dilation.mesh a b) (place s 0 a F) =
      a.val^d * response s h d z b F := by
  change (a.val*b.val)^d * ⟪place s 0 (Dilation.mesh a b) (realize s h z),place s 0 a F⟫ =
    a.val^d * (b.val^d * ⟪place s 0 b (realize s h z),F⟫)
  rw [← Vertex.compose_scale,LinearIsometry.inner_map_map,
    Real.mul_rpow a.property.le b.property.le,mul_assoc]

theorem inversion_pair (d : ℝ) (z : space Q Δ) {x : Point 2} {a : Block}
    (ha : Within (remote x r) a) :
    ⟪insertion s h d z x r,raw s.regular.products a⟫ =
      response s h d z (rev r) (raw s.regular.products (image Δ x a)) := by
  have he := Vertex.inversion_pair s h z ha
  rw [Vertex.insertion,real_inner_smul_left,Vertex.response_apply,rev] at he
  dsimp only at he
  rw [inv_pow] at he
  rw [insertion,real_inner_smul_left,response,rev]
  dsimp only
  rw [Real.inv_rpow r.property.le]
  exact congrArg ((r.val^d)⁻¹ * ·)
    (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 3 r.property.ne')) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward
end
