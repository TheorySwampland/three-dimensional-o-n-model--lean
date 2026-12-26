module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus.Limit
import Mathlib.Tactic

/-! Local and global weighted comparison, including integrability of the
singular quotient. The outer region uses only the ordering of the weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r F G : X → ℝ}
    {h A a : ℝ}

namespace Input

variable (u : Input μ r F G h A)
include u

theorem small (ha : 0 < a) (hah : a ≤ h) :
    IntegrableOn (fun x => F x / r x) {x | r x ≤ a} μ ∧
      (∫ x in {x | r x ≤ a}, F x / r x ∂μ) ≤ 32*A*a/h^2 * ∫ x, G x ∂μ := by
  obtain ⟨hi,hl⟩ := u.limit ha hah
  have hg : 0 ≤ ∫ x, G x ∂μ := integral_nonneg_of_ae u.right
  have hA := u.nonneg
  refine ⟨hi,hl.trans ?_⟩
  gcongr
  norm_num

theorem outside (hle : ∀ᵐ x ∂μ, F x ≤ G x) :
    IntegrableOn (fun x => F x / r x) {x | r x ≤ h}ᶜ μ ∧
      (∫ x in {x | r x ≤ h}ᶜ, F x / r x ∂μ) ≤ (∫ x, G x ∂μ)/h := by
  let S := {x | r x ≤ h}ᶜ
  have hm : MeasurableSet S := (measurableSet_le u.measurable measurable_const).compl
  have he : ∀ᵐ x ∂μ.restrict S, F x / r x ≤ G x / h := by
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hle,ae_restrict_of_ae u.right]
      with x hx hg hp
    have hh : h < r x := lt_of_not_ge hx
    exact div_le_div₀ hp hg u.pos hh.le
  have hf := u.second.div_const h
  have hi : IntegrableOn (fun x => F x / r x) S μ := by
    refine hf.restrict.mono' u.quotient_measurable.restrict ?_
    filter_upwards [ae_restrict_of_ae u.quotient_nonneg,he] with x hp hx
    exact (Real.norm_of_nonneg hp).trans_le hx
  refine ⟨hi,(integral_mono_ae hi hf.restrict he).trans ?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right (setIntegral_le_integral u.second u.right) u.pos.le

theorem total (hle : ∀ᵐ x ∂μ, F x ≤ G x) :
    Integrable (fun x => F x / r x) μ ∧
      (∫ x, F x / r x ∂μ) ≤ (1+32*A)/h * ∫ x, G x ∂μ := by
  obtain ⟨hi,h₁⟩ := u.small u.pos le_rfl
  obtain ⟨ho,h₂⟩ := u.outside hle
  have ht : Integrable (fun x => F x / r x) μ := by
    simpa only [union_compl_self,integrableOn_univ] using hi.union ho
  refine ⟨ht,?_⟩
  have hm : MeasurableSet {x | r x ≤ h} := measurableSet_le u.measurable measurable_const
  rw [← integral_add_compl hm ht]
  refine (add_le_add h₁ h₂).trans_eq ?_
  have hh := u.pos
  field_simp
  ring

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus
end
