module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Scale

/-! Similarity covariance of the realized scalar insertion. The
action is on the same physical Hilbert space and scales both its
center and its aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Stress
open QFTInfra.Foundation (Point)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Bond.Single (field field_mul reciprocalScale)
open Annulus (move move_zero)

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q)

private theorem move_field (a : Spacing) (x : Point 2) (ω : Field 2) :
    move x (field Δ a ω) = field Δ a (move (a.val • x) ω) := by
  apply ContinuousLinearMap.ext
  intro f
  change a.val^(Δ-3) * ω (Dilation.pull (reciprocalScale a) (SchwartzMap.compSubConstCLM ℝ x f)) =
    a.val^(Δ-3) * ω (SchwartzMap.compSubConstCLM ℝ (a.val • x) (Dilation.pull (reciprocalScale a) f))
  refine congrArg (fun p => a.val^(Δ-3) * ω p) ?_
  apply SchwartzMap.ext
  intro y
  change f (a.val⁻¹ • y - x) = f (a.val⁻¹ • (y - a.val • x))
  rw [smul_sub,smul_smul,inv_mul_cancel₀ a.property.ne',one_smul]

theorem scale_place (a b : Spacing) (x : Point 2) (F : Radial.Ambient Q) :
    place s 0 a (place s x b F) = place s (a.val • x) (Dilation.mesh a b) F := by
  have he (ω : Field 2) : affine Δ x b (affine Δ 0 a ω) =
      affine Δ (a.val • x) (Dilation.mesh a b) ω := by
    simp only [affine,Function.comp_apply,move_zero,move_field]
    have hw : Dilation.mesh a b = Dilation.mesh b a := Subtype.ext (mul_comm ..)
    rw [hw,field_mul]
  apply Lp.ext
  refine ((Lp.coeFn_compMeasurePreserving _ (preserving s 0 a)).trans
    ((preserving s 0 a).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving _ (preserving s x b)))).trans ?_
  refine Filter.EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving _ (preserving s (a.val • x) (Dilation.mesh a b))).symm
  exact .of_forall fun ω => congrArg F (he ω)

theorem scale_insertion (z : space Q Δ) (a b : Spacing) (x : Point 2) :
    place s 0 a (insertion s h z x b) =
      a.val^3 • insertion s h z (a.val • x) (Dilation.mesh a b) := by
  rw [insertion,insertion,map_smul]
  change (b.val^3)⁻¹ • place s 0 a (place s x b (realize s h z)) =
    a.val^3 • (((a.val*b.val)^3)⁻¹ • place s (a.val • x) (Dilation.mesh a b) (realize s h z))
  rw [scale_place,mul_pow,mul_inv,smul_smul,
    mul_inv_cancel_left₀ (pow_ne_zero 3 a.property.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
