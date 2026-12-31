module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Pass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The microscopic correction is unique inside the range of the
actual injection. Every symmetry and weight commuting with the
original pair therefore commutes with this same correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem invariant {Q : V →L[ℝ] E} (P : V ≃L[ℝ] V) (W : E ≃L[ℝ] E)
    (h : ∀ x, W (Q x) = Q (P x)) : conjugate P W Q = Q := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨v,rfl⟩ := P.surjective x
  rw [intertwine,h]

structure Inlet (Q : V →L[ℝ] E) (J : E →L[ℝ] V) where
  B : E →L[ℝ] V
  right : ∀ x, Q (B x) = x
  cost : ‖B‖ ≤ ‖J‖ * 2
  error : ‖J - B‖ ≤ ‖J‖ * (‖1 - Q.comp J‖ * 2)
  commute : ∀ (P : V ≃L[ℝ] V) (W : E ≃L[ℝ] E),
    (∀ x, W (Q x) = Q (P x)) → (∀ y, P (J y) = J (W y)) → ∀ y, P (B y) = B (W y)

theorem inlet [CompleteSpace E] {Q : V →L[ℝ] E} {J : E →L[ℝ] V}
    (h : ‖1 - Q.comp J‖ ≤ 1/2) : Nonempty (Inlet Q J) := by
  obtain ⟨W,hw,hn⟩ := correction Q J h
  have hi : Function.Injective (Q.comp J) := by
    intro x y he
    have hh := (1 - Q.comp J).le_of_opNorm_le h (x-y)
    change ‖x-y-Q.comp J (x-y)‖ ≤ _ at hh
    rw [map_sub,he,sub_self,sub_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hh]))
  refine ⟨J.comp W,hw,(J.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _)),?_,?_⟩
  · have he : J.comp W - J = J.comp ((1 - Q.comp J).comp W) := by
      refine ContinuousLinearMap.ext fun x => ?_
      change J (W x) - J x = J (W x - Q (J (W x)))
      rw [hw,map_sub]
    rw [norm_sub_rev,he]
    exact (J.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (((1 - Q.comp J).opNorm_comp_le W).trans
        (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) (norm_nonneg _))
  intro P U hq hj y
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hj]
  apply congrArg J
  apply hi
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← hj,← hq,hw,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
