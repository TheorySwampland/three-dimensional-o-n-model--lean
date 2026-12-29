module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Exchange.Read

/-! Identify the projected difference of two insertion orders on the physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange

open Filter
open scoped Topology ComplexInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def gap (A P B : E →L[ℂ] E) : E →L[ℂ] E := A * P * B - B * P * A

omit [CompleteSpace E] in
theorem gap_inner (A P B : E →L[ℂ] E) (x y : E) :
    ⟪x,gap A P B y⟫ = ⟪x,A (P (B y))⟫ - ⟪x,B (P (A y))⟫ := by
  rw [gap,sub_apply,inner_sub_right]
  rfl

theorem projected (J : H →ₗᵢ[ℂ] E) {A P B : E →L[ℂ] E} {X Y : H →L[ℂ] H}
    (hA : ∀ x y, ⟪x,X y⟫ = ⟪J x,A (J y)⟫)
    (hP : ∀ x y, ⟪x,P y⟫ = ⟪P x,y⟫)
    (hB : star B = B) (hY : star Y = Y)
    (hc : ∀ x, P (B (J x)) = J (Y x)) (x y : H) :
    ⟪J x,gap A P B (J y)⟫ = ⟪x,X (Y y)⟫ - ⟪x,Y (X y)⟫ := by
  rw [ContinuousLinearMap.star_eq_adjoint] at hB hY
  rw [gap_inner,hc,← hA,← ContinuousLinearMap.adjoint_inner_left B,hB,hP,hc,← hA,
    ← ContinuousLinearMap.adjoint_inner_left Y,hY]

theorem average_commute {X Y : H →L[ℂ] H} (hc : Commute X Y) (hY : star Y = Y) :
    Commute ((2 : ℂ)⁻¹ • (X + star X)) Y := by
  have he := congrArg star hc.eq
  rw [star_mul,star_mul,hY] at he
  show ((2 : ℂ)⁻¹ • (X + star X)) * Y = Y * ((2 : ℂ)⁻¹ • (X + star X))
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,hc.eq,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Exchange
end
