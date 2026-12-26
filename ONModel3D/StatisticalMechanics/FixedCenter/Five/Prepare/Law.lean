module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare.Size

/-! The endpoint laws have the prescribed logarithmic slopes. Regularity
and order hold for any optimal plan for the truncated cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare

open Set MeasureTheory
open Split (Weight plus_weight minus_weight density)
open Transport (Cross HasDensity Regular)
open Heat (RegularCost LogSlope SlopeBound)
open Angular (Sp Sq)

namespace Input

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : Input V E)

theorem left : Weight A.d A.P := plus_weight _ _ A.net.strength _ _
theorem right : Weight A.d A.Q := minus_weight _ _ A.net.strength _ _

theorem law_left : HasDensity (Icc 0 A.d) (density A.d A.P) A.μ := A.left.hasDensity A.box
theorem law_right : HasDensity (Icc 0 A.d) (density A.d A.Q) A.ν := A.right.hasDensity A.box

theorem cross : Cross (Icc 0 A.d) (density A.d A.P) (density A.d A.Q) :=
  Split.normalize_cross A.box A.left A.right (Split.plus_cross _ _ A.net.strength _ _)

theorem cost : RegularCost A.c (2*A.h) := Heat.regular_truncated A.cut

theorem regular : Regular (Icc 0 A.d) A.c A.π := by
  have := A.left.prob A.box
  have := A.right.prob A.box
  exact Transport.regular A.law_left A.law_right A.cost.toSmooth A.cost.curvature A.cost.bound A.opt

theorem order : ∀ᵐ z ∂A.π, z.2 ≤ z.1 := by
  have := A.left.prob A.box
  have := A.right.prob A.box
  exact A.regular.ordered A.law_left A.law_right A.cross A.cost.toSmooth A.opt

theorem plan_prob : IsProbabilityMeasure A.π := by
  have := A.left.prob A.box
  exact A.opt.toIsPlan.probability

theorem slope_left : LogSlope A.d (density A.d A.P) (Sp A.u A.v A.J A.s₀ A.d) :=
  Angular.logSlope_plus A.net A.box A.s₀

theorem slope_right : LogSlope A.d (density A.d A.Q) (Sq A.u A.v A.J A.s₀ A.d) :=
  Angular.logSlope_minus A.net A.box A.s₀

theorem slope_bound :
    ∃ a b, SlopeBound A.d (Sp A.u A.v A.J A.s₀ A.d) (Sq A.u A.v A.J A.s₀ A.d)
        (2*A.h) (score A.D * A.k) a b ∧
      (∫ x, a x ∂A.μ) + (∫ y, b y ∂A.ν) ≤ score A.D * A.total := by
  obtain ⟨a,b,hb,he⟩ := (Classical.choose_spec (Charge.charge A.D power power_gt power_lt)).2
    A.net A.s₀ A.box A.radius_pos A.radius_one A.cut.le A.cut_one A.ge A.degree
  refine ⟨a,b,hb,he.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left A.budget_le (score_pos A.D).le

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare
end
