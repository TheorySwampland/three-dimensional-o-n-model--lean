module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Vacuum
import UniqueCFT.Analysis.Modular.Exchange

/-! A vacuum lift intertwines the observable and its adjoint on the
entire magnetic subspace. Separatingness makes this lift unique. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open UniqueCFT.Modular (Cyclic)
open scoped InnerProductSpace

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : E →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H} {Ω : E}
    {X : E →L[ℂ] E} {Y : H →L[ℂ] H}

theorem lift_adjoint (hΩ : Cyclic M.commutant (J Ω))
    (hc : ∀ B ∈ M.commutant, Commute X (compress J B)) (hY : Y ∈ M)
    (h : Y (J Ω) = J (X Ω)) (x : E) :
    star Y (J x) = J (star X x) := by
  apply ext_inner_left ℂ
  suffices he : (fun y => ⟪y,star Y (J x)⟫_ℂ) = fun y => ⟪y,J (star X x)⟫_ℂ from congrFun he
  apply DenseRange.equalizer hΩ (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)
  funext B
  change ⟪B.val (J Ω),star Y (J x)⟫_ℂ = ⟪B.val (J Ω),J (star X x)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp B.property _ hY,
    mul_apply_eq_comp, h, ← compress_inner, ← compress_inner,
    ← mul_apply_eq_comp, (hc _ B.property).symm.eq, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Exact local lift with the same norm and a reducing magnetic image. -/
theorem strong_lift (hΩ : Cyclic M.commutant (J Ω))
    (hc : ∀ B ∈ M.commutant, Commute X (compress J B)) :
    ∃ Y ∈ M, ‖Y‖ = ‖X‖ ∧ (∀ x, Y (J x) = J (X x)) ∧
      (∀ x, star Y (J x) = J (star X x)) := by
  obtain ⟨Y,hY,hb,h⟩ := lift_vacuum J hΩ hc
  have ha := lift_adjoint hΩ hc hY h
  have hc' : ∀ B ∈ M.commutant, Commute (star X) (compress J B) := by
    intro B hB
    rw [commute_star_comm, ← compress_star]
    exact hc _ (star_mem hB)
  have hm : ∀ x, Y (J x) = J (X x) := by
    simpa only [star_star] using lift_adjoint hΩ hc' (star_mem hY) (ha Ω)
  refine ⟨Y, hY, le_antisymm hb ?_, hm, ha⟩
  apply X.opNorm_le_bound (norm_nonneg Y)
  intro x
  rw [← J.norm_map (X x), ← hm, ← J.norm_map x]
  exact Y.le_opNorm _

theorem compress_commutes (h : ∀ x, Y (J x) = J (X x))
    (ha : ∀ x, star Y (J x) = J (star X x)) {B : H →L[ℂ] H} (hb : Commute Y B) :
    Commute X (compress J B) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, compress_inner, compress_inner, ← ha, ← h,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← mul_apply_eq_comp, hb.eq, mul_apply_eq_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
