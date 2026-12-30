module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Unitary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region
import Mathlib.Tactic.Linarith

/-! A local orthogonal projection is the average of the identity and a unitary. Its
action on a finite list of vectors lifts exactly, before compression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch

open Filter Equator.Loop.Time.Light
open Equator.Rigid.Special.Axis.Purity.Insert (unitary_lift)
open Ultra (Space operator operators)
open Recover (pullback pullback_inner Localized)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem lift_eq (J : H →ₗᵢ[ℂ] E) {T : E →L[ℂ] E} (hb : ‖T‖ ≤ 1) {A : H →L[ℂ] H}
    (hu : A ∈ unitary (H →L[ℂ] H)) {x : H} (he : pullback J T x = A x) :
    T (J x) = J (A x) := by
  have hn : ‖T (J x)‖ ≤ ‖x‖ := (T.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hb).trans_eq (J.norm_map _))
  have hz : ‖J (A x) - T (J x)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),J.norm_map,← pullback_inner,he,← norm_sq_eq_re_inner (𝕜 := ℂ),
      ContinuousLinearMap.norm_map_of_mem_unitary hu]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hn 2]
  exact (sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
    (le_antisymm hz (sq_nonneg _))))).symm

private theorem reflect_unitary {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) :
    Q + Q - 1 ∈ unitary (H →L[ℂ] H) := by
  have hs : star Q = Q := hQ.isSelfAdjoint
  have id : Q * Q = Q := hQ.isIdempotentElem
  rw [Unitary.mem_iff,star_sub,star_add,star_one,hs]
  simp only [and_self,sub_mul,mul_sub,add_mul,mul_add,mul_one,one_mul,id]
  abel

omit [CompleteSpace H] in
private theorem half_bound {T : H →L[ℂ] H} (hb : ‖T‖ ≤ 1) :
    ‖(1 / 2 : ℂ) • (T + 1)‖ ≤ 1 := by
  rw [norm_smul,norm_div,norm_one,Complex.norm_two]
  have h₁ : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith [norm_add_le T (1 : H →L[ℂ] H)]

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {P : Patch}
    {J : H →ₗᵢ[ℂ] Space V Wave.Layer} {M : VonNeumannAlgebra H}

private theorem average (V : Ultrafilter Index) (X : operators Wave.Layer)
    (hn : ∀ p, ‖X.val p‖ ≤ 1) :
    let A : operators Wave.Layer := ⟨fun p => (1 / 2 : ℂ) • (X.val p + 1),1,fun p => half_bound (hn p)⟩
    operator V A = (1 / 2 : ℂ) • (operator V X + 1) := by
  intro A
  refine Ultra.operator_ext V fun x => ?_
  rw [smul_apply,add_apply,one_apply_eq_self,Ultra.operator_vector,Ultra.operator_vector,← map_add,← map_smul]
  rfl

/-- The ambient lift of the projection on the chosen test vectors. -/
theorem projection_lift (hV : (V : Filter Index) ≤ Equator.Loop.Time.Light.mesh U)
    (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p) (hl : Localized V J P M)
    {Q : H →L[ℂ] H} (hm : Q ∈ M) (hq : IsStarProjection Q) (s : Finset H) :
    ∃ X : operators Wave.Layer, Wave.On V P X ∧ (∀ p, ‖X.val p‖ ≤ 1) ∧
      ∀ x ∈ s, operator V X (J x) = J (Q x) := by
  have hu := reflect_unitary hq
  obtain ⟨X,hX,hn,he⟩ := unitary_lift hV hP hl (sub_mem (add_mem hm hm) (one_mem _)) hu s
  let A : operators Wave.Layer := ⟨fun p => (1 / 2 : ℂ) • (X.val p + 1),1,fun p => half_bound (hn p)⟩
  refine ⟨A,?_,fun p => half_bound (hn p),fun x hx => ?_⟩
  · filter_upwards [hX] with p hp
    obtain ⟨hs,B,hB⟩ := hp
    refine ⟨hs,(1 / 2 : ℂ) • (B + 1),?_⟩
    change (1 / 2 : ℂ) • (X.val p + 1) = _
    rw [← Edge.regionHom_apply,map_smul,map_add,map_one,Edge.regionHom_apply,hB]
  · have h₁ : ‖operator V X‖ ≤ 1 := Ultra.norm_operator V zero_le_one (.of_forall hn)
    have h₂ : operator V A = (1 / 2 : ℂ) • (operator V X + 1) := average V X hn
    rw [h₂,smul_apply,add_apply,one_apply_eq_self,lift_eq J h₁ hu (he x hx),← map_add,← map_smul,
      sub_apply,one_apply_eq_self,sub_add_cancel,add_apply,← two_smul ℂ,← mul_smul,one_div,
      inv_mul_cancel₀ two_ne_zero,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch
end
