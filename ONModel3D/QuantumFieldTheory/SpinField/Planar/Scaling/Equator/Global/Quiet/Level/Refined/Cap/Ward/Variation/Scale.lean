module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Heat
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The two endpoint translations at zero are radial heat. Their
composition with the middle heat reproduces one fixed regular
radius in the derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Critical Filter Set
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (axis)
open Selection.Letter.Packet.Field
open Plane.Vertex (unit)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (UnitRadius Regular flow flow_mul flow_symm flow_contract
  raised lowered raised_lift lift_raw shrink_raw transverse_bound flow_lift S_deriv
  lift_shrink shrink_mul dense_lift)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a m k t : ℝ} {l : Spacing}
    (s : Radial.System Q Δ) (j : Plane.Vertex.Joint Q)
local notation "E" => space Q Δ
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "L₀" => 𝓝[≠] (0:ℝ)

open Shift (transport)
open Rigid.Special
open Plane.Vertex (chart chart_inside chart_inward)

theorem zero (hl : UnitRadius l.val) (x : E) :
    transport s j 0 l unit x = flow K₁ Δ l.val x := by
  let X : Radial.interior Q 0 l := ⟨_,chart_inside s 0 l j x⟩
  have he : l.val = unit.val*l.val := (one_mul _).symm
  exact (Interior.read_nested s unit he hl.2 X).trans
    (congrArg _ (chart_inward s 0 l j x))

theorem adjoint_zero (hl : UnitRadius l.val) (x : E) :
    (transport s j 0 l unit).adjoint x = flow K₁ Δ l.val x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left,zero s j hl,
    flow_symm s.geometry.conformal s.geometry.bounded hl]

include s in
theorem merge (ha : Regular a) (hm : UnitRadius m) (hk : Regular k)
    (he : a*m=k) (i : Fin 3) (v : E) :
    raised K₁ Δ ha.radius i (flow K₁ Δ m v) = raised K₁ Δ hk.radius i v := by
  subst k
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  refine (dense_lift K₁ Δ).induction_on
    (p := fun z => raised K₁ Δ ha.radius i (flow K₁ Δ m z) =
      raised K₁ Δ hk.radius i z) v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro z
  rw [flow_lift hc hb hm,← lift_shrink K₁ Δ hm,
    raised_lift hc hb (transverse_bound hc hb) ha,
    raised_lift hc hb (transverse_bound hc hb) hk,shrink_mul]

theorem regular_mul (ha : Regular a) (hm : UnitRadius m) : Regular (a*m) := by
  obtain ⟨x,y,hx,hy,he,rfl⟩ := ha.factor
  have hd : Stress.Insertion.Radial.Deep (y*m) :=
    ⟨hy.1.mul hm,by rw [← mul_assoc]; exact hy.2.mul hm⟩
  exact ⟨ha.radius.mul hm,x,y*m,hx,hd,(mul_le_of_le_one_right hy.1.1.le hm.2).trans_lt he,
    (mul_assoc _ _ _).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end
