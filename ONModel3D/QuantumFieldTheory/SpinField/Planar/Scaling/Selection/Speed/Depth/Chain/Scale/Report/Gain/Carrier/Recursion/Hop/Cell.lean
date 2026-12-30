module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A change to the units of one cell takes an exterior reading of
the block to an exterior reading of that cell. Placing a radial state
there and reading at the wall gives exactly the cell operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop

open Critical MeasureTheory Stress
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (remote)
open Selection.Letter.Packet.Field.Annulus (move move_zero move_add)
open Thermal.Bond.Single (field field_mul reciprocalScale)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {e : Site}

/-- The inverse of the change to cell units. -/
theorem affine_cell (Δ : ℝ) (R : Spacing) (m : ℕ) (e : Site) :
    Function.LeftInverse (affine Δ (-(R.val • embed e)) (reciprocalScale (cell m)))
      (affine Δ (R.val • spot m e) (cell m)) := by
  intro ω
  have hc : (cell m).val • (R.val • embed e) = R.val • spot m e := smul_comm _ _ _
  have hu : Dilation.mesh (reciprocalScale (cell m)) (cell m) = unit :=
    Subtype.ext (inv_mul_cancel₀ (cell m).property.ne')
  simp only [affine,Function.comp_apply,move_field,smul_neg,hc,move_add,neg_add_cancel,move_zero,
    ← field_mul,hu]
  apply ContinuousLinearMap.ext
  intro f
  change (1:ℝ)^(Δ-3) * ω (Dilation.pull (reciprocalScale unit) f) = ω f
  rw [Real.one_rpow,one_mul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  change f ((1:ℝ)⁻¹ • x) = _
  rw [inv_one,one_smul]

theorem cell_remote (Δ : ℝ) (R : Spacing) (hm : 8 ≤ width m) (he : e ∈ box m) :
    @Measurable (Field 2) (Field 2) (info (remote 0 R)) (info (remote 0 R))
      (affine Δ (-(R.val • embed e)) (reciprocalScale (cell m))) := by
  refine affine_info Δ _ _ (fun y hy => ?_)
  change R.val < radius (((cell m).val⁻¹)⁻¹ • (y - -(R.val • embed e)) - 0) at hy
  change R.val < radius (y - 0)
  have hc : (cell m).val • (R.val • embed e) = R.val • spot m e := smul_comm _ _ _
  rw [sub_zero,inv_inv,sub_neg_eq_add,smul_add,hc,Geometry.interaction_radius] at hy
  rw [sub_zero,Geometry.interaction_radius]
  by_contra! h
  have ht := hy.trans_le (Current.Multiple.radius_triangle _ _)
  rw [Geometry.radius_smul (cell m).property.le,Geometry.radius_smul R.property.le] at ht
  have hspot := spot_cell hm he
  rw [Geometry.interaction_radius] at hspot
  linarith only [ht,mul_le_mul_of_nonneg_left h (cell m).property.le,
    mul_le_mul_of_nonneg_left hspot R.property.le]

variable (s : Radial.System Q Δ) (h : Joint Q)

theorem place_cell (R r : Spacing) (x : Point 2) (z : space Q Δ) :
    place s (R.val • x) r (chart s h 0 R z) = place s 0 R (chart s h x r z) := by
  change place s (R.val • x) r (place s 0 R (realize s h z)) =
    place s 0 R (place s x r (realize s h z))
  rw [scale_place,place_shift s (R.val • x),compose_scale,
    show Dilation.mesh r R = Dilation.mesh R r from Subtype.ext (mul_comm _ _),← place_shift]

theorem cell_read (R : Spacing) {x : Point 2} {r : Spacing} (hx : radius x+r.val ≤ 1)
    (z : space Q Δ) :
    ∃ hm : place s (R.val • x) r (chart s h 0 R z) ∈ Radial.interior Q 0 R,
      Radial.inward s 0 R ⟨_,hm⟩ = hop s h x r hx z := by
  rw [place_cell]
  let P : Radial.interior Q 0 unit := ⟨_,interior_unit s hx (chart_inside s x r h z)⟩
  exact ⟨chamber_place s 0 R P.property,inward_place s 0 R P⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop
end
