module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Velocity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp

/-! Moving the center on the adjoint side gives the lowering operator.
The radius converts physical displacement to the inner unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter Metric MeasureTheory
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (axis)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Regular Deep raised lowered raised_lift lowered_lift
  move_K_one transverse_bound Word vector inner_vector_ext)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {r a R : Spacing}
    (s : Radial.System Q Δ) (j : Vertex.Joint Q)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)

open Vertex (unit)

include s in
theorem paired {a : ℝ} (ha : Regular a) (i : Fin 3) (v y : space Q Δ) :
    ⟪v,lowered K₁ Δ ha.radius i y⟫ = a * ⟪y,raised K₁ Δ ha.radius i v⟫ := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  let f := raised K₁ Δ ha.radius i
  let g := lowered K₁ Δ ha.radius i
  refine (Stress.Insertion.Radial.dense_lift K₁ Δ).induction_on
    (p := fun u => ⟪u,g y⟫ = a * ⟪y,f u⟫) v (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
  let u := Stress.Insertion.Radial.lift K₁ Δ p
  refine (Stress.Insertion.Radial.dense_lift K₁ Δ).induction_on
    (p := fun w => ⟪u,g w⟫ = a * ⟪w,f u⟫) y (isClosed_eq (by fun_prop) (by fun_prop)) fun q => ?_
  dsimp only [f,g,u]
  rw [lowered_lift hc hb (transverse_bound hc hb) ha,
    raised_lift hc hb (transverse_bound hc hb) ha,move_K_one hc ha.radius]

theorem adjoint (hr : Regular r.val) (i : Fin 3) (v y : space Q Δ) :
    HasDerivAt (fun t : ℝ => ⟪(transport s j (t • axis i) r unit).adjoint v,y⟫)
      ⟪r.val⁻¹ • lowered K₁ Δ hr.radius i v,y⟫ 0 := by
  have h := (hasDerivAt_const (0:ℝ) v).inner ℝ (velocity s j hr i y)
  rw [inner_zero_left,add_zero] at h
  rw [real_inner_smul_left,real_inner_comm y,paired s hr,inv_mul_cancel_left₀ r.property.ne']
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    ContinuousLinearMap.adjoint_inner_left _ _ _)

theorem adjoint_scaled (hr : Regular r.val) (i : Fin 3) (v y : space Q Δ) :
    HasDerivAt (fun t : ℝ => ⟪(transport s j ((r.val*t) • axis i) r unit).adjoint v,y⟫)
      ⟪lowered K₁ Δ hr.radius i v,y⟫ 0 := by
  have ht : HasDerivAt (fun t : ℝ => r.val*t) r.val 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul r.val
  have he := (adjoint s j hr i v y).scomp_of_eq 0 ht (mul_zero _).symm
  rw [smul_eq_mul,real_inner_smul_left,mul_inv_cancel_left₀ r.property.ne'] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
