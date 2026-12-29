module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Board
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend

/-! Recover an interior state from the estimate on exterior tests.
Both the estimate and the subsequent heat equation are evaluated on
the physical space after the same dilation has been removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Real Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : ℝ → E →L[ℝ] E} {J : E →L[ℝ] E} {H : ℝ → ℝ → E →L[ℝ] E}
    {y : ℝ → E} {η : ℝ} {U : Set E}

private theorem recover (hJ : J.toLinearMap.IsSymmetric) (hD : DenseRange J)
    (hU : Dense U) {B : ℝ} (hB : 0 ≤ B) {z : E}
    (h : ∀ v ∈ U, |⟪z,v⟫| ≤ B * ‖J v‖) :
    ∃ x : E, ‖x‖ ≤ B ∧ J x = z := by
  let L := (innerSL ℝ z).toLinearMap
  have hb (v : E) : ‖L v‖ ≤ B * ‖J.toLinearMap v‖ := by
    rw [Real.norm_eq_abs]
    exact closure_minimal (s := U) (t := {v : E | |⟪z,v⟫| ≤ B * ‖J v‖})
      (fun v hv => h v hv) (isClosed_le (continuous_const.inner continuous_id).abs
        (continuous_const.mul J.continuous.norm)) (hU v)
  let φ := L.extendOfNorm J.toLinearMap
  let x := (InnerProductSpace.toDual ℝ E).symm φ
  have hx (v : E) : ⟪x,v⟫ = φ v := InnerProductSpace.toDual_symm_apply
  refine ⟨x,?_,?_⟩
  · have he : ‖φ x‖ ≤ B * ‖x‖ :=
      LinearMap.norm_extendOfNorm_apply_le (show DenseRange J.toLinearMap from hD) B hb x
    rw [← hx,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq] at he
    rcases (norm_nonneg x).eq_or_lt with h₀ | h₀
    · exact h₀.symm.trans_le hB
    exact le_of_mul_le_mul_right he h₀
  have he (v : E) : ⟪J x,v⟫ = ⟪z,v⟫ :=
    (show ⟪J x,v⟫ = ⟪x,J v⟫ from hJ _ _).trans ((hx _).trans
      (LinearMap.extendOfNorm_eq (show DenseRange J.toLinearMap from hD) ⟨B,hb⟩ v))
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
    (by rw [inner_sub_left,he,sub_self]))

/-- Test the exterior estimate and the heat identity on a dense linear
family. The heat identity transports the recovered state to all larger
radii. It does not replace the radial heat step by the mirror map. -/
theorem board (hJ : J.toLinearMap.IsSymmetric) (hD : DenseRange J)
    (hU : Dense U) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ r : ℝ, ∀ v ∈ U,
      |⟪y r,v⟫| ≤ A * exp (-(4*r) + η*|r|) * ‖J v‖)
    (hm : ∀ r t : ℝ, r ≤ t → y t = H r t (y r))
    (ht : ∀ r t : ℝ, r ≤ t → ∀ v ∈ U, H r t (J v) = J (S (t-r) v)) :
    Board S J.toLinearMap y η := by
  refine ⟨A,fun r => ?_⟩
  obtain ⟨x,hx,he⟩ := recover hJ hD hU (mul_nonneg hA (exp_pos _).le) (hb r)
  refine ⟨x,hx,fun t hrt => ?_⟩
  rw [hm r t hrt,← he]
  exact closure_minimal (s := U) (t := {v | H r t (J v) = J (S (t-r) v)})
    (fun v hv => ht r t hrt v hv) (isClosed_eq ((H r t).continuous.comp J.continuous)
      (J.continuous.comp (S (t-r)).continuous)) (hU x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
