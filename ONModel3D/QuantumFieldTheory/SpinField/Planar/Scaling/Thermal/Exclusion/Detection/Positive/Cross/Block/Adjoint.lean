module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Projection

/-! Strict ground pairing identifies the face on which a charge
projection vanishes. The adjoint of the positive complement lands
in this face, hence the projection is orthogonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Selection.Threshold (Fiber)
open Mixing (Order)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {P : Fiber} {χ : P.Charge} {x y : P.E}

theorem vanishes (hx : x ∈ P.positive) (he : ⟪x,P.ground χ⟫_ℝ = 0) : P.project χ x = 0 := by
  by_contra hn
  have hs := P.strict χ x hx hn
  rw [P.pairing,he] at hs
  exact lt_irrefl _ hs

variable [CompleteSpace P.E] (ho : Order P χ)
include ho

theorem drop (hx : x ∈ P.positive) :
    P.project χ (adjoint (P.project χ) x) = P.project χ x := by
  have hp : x - adjoint (P.project χ) x ∈ P.positive := by
    apply (ho.dual _).mpr
    intro z hz
    rw [inner_sub_left,ContinuousLinearMap.adjoint_inner_left,← inner_sub_right]
    exact (ho.dual x).mp hx _ (ho.complement z hz)
  have he := vanishes (χ := χ) hp (by
    rw [inner_sub_left,ContinuousLinearMap.adjoint_inner_left,P.own,sub_self])
  rw [map_sub] at he
  exact (sub_eq_zero.mp he).symm

theorem self_adjoint (x : P.E) : adjoint (P.project χ) x = P.project χ x := by
  have hd (x : P.E) : P.project χ (adjoint (P.project χ) x) = adjoint (P.project χ) x := by
    refine sub_eq_zero.mp (Model.determines ho fun z hz => ?_)
    rw [inner_sub_right,← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right,drop ho hz,
      ContinuousLinearMap.adjoint_inner_right,sub_self]
  refine ext_inner_right ℝ fun y => ?_
  rw [← hd x,← ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_left,hd y,ContinuousLinearMap.adjoint_inner_right]

theorem symmetric (x y : P.E) : ⟪P.project χ x,y⟫_ℝ = ⟪x,P.project χ y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,self_adjoint ho]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
