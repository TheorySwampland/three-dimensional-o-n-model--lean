module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare.Law

/-! Discount the ordinary slope moment by the Young weight. The resulting
allowance bounds the interpolation entropy uniformly in the time parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare

open MeasureTheory Set
open Transport (point volumeDensity)
open Chain (ordinaryMoment allowance)

namespace Input

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : Input V E)

theorem ordinary_le :
    A.k ^ (1-power) * (∫ z, ordinaryMoment A.u A.v A.J A.d power z ∂A.π) ≤
      ordinary A.D * A.total := by
  have ho := (Classical.choose_spec (Charge.ordinary A.D power power_gt power_lt)).2
    A.net A.s₀ A.box A.radius_pos A.radius_one A.degree A.opt.toIsPlan A.order
  have hs := Charge.budget_scale A.net A.s₀ A.box power_gt power_lt
    A.radius_pos A.radius_one A.ge A.degree
  have hk := zero_le_one.trans A.ge
  refine (mul_le_mul_of_nonneg_left ho (Real.rpow_nonneg hk (1-power))).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hs
    (mul_pos (ordinary_pos A.D) (Charge.poly_pos A.K)).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left A.budget_le (ordinary_pos _).le)

theorem allowance_le :
    allowance A.u A.v A.J A.d power A.k A.h A.π ≤ (2 + ordinary A.D) * A.total := by
  change A.k * A.trialCost +
    A.k ^ (1-power) * (∫ z, ordinaryMoment A.u A.v A.J A.d power z ∂A.π) +
    A.trialCost / A.h ^ 2 ≤ _
  linarith only [A.trial_weight, A.trial_div, A.ordinary_le]

theorem entropy (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    let ρ := A.π.map (point s)
    let m := Split.density A.d (Split.base A.u A.v A.J A.d)
    ρ ≪ volume ∧ (∀ᵐ x ∂ρ, x ∈ Icc 0 A.d) ∧
      Integrable (fun x => Real.log (volumeDensity ρ x / m x)) ρ ∧
      (∫ x, Real.log (volumeDensity ρ x / m x) ∂ρ) ≤
        A.D*A.t^2*Fintype.card V + s*(1-s)*A.amount := by
  obtain ⟨h1,h2,h3,h4⟩ := (Classical.choose_spec (Chain.angular A.D)).2
    A.net A.box A.small_one A.shift power_gt.le power_lt.le A.ge A.cut A.cut_one
    (Ioo_subset_Icc_self hs) A.opt
  refine ⟨h1,h2,h3,h4.trans (add_le_add le_rfl ?_)⟩
  rw [mul_assoc (s * (1 - s))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le))
  refine (mul_le_mul_of_nonneg_left A.allowance_le (angle_pos _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coefficient_angle A.D) A.total_nonneg

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare
end
