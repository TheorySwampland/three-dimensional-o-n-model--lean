module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Entry
import Mathlib.Tactic

/-! Uniform fourth moment for each entire row of the derivative.
Only the summable sign tail and a bounded longitudinal field enter
the constant, independently of the volume and boundary periods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
open Sign (axis action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {β h K : ℝ} {p : Site →+ T} {a : T → T → ℝ}
  {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

def secondCost (β K : ℝ) :=
  (16 * scale β + 8 * scale β ^ 2 * (49*K)) * (49*K) +
    4 + (4 + 8 * scale β * (49*K)) +
    4 * (scale β + 6 * β) * (49*K) +
    6 * (scale β * scale β) * (8 * (49*K)^2)

omit [IsProbabilityMeasure μ] in
theorem Budget.sum_entry (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β) (i : T) :
    ∑ j, entryCost β K p a i j ≤ secondCost β K := by
  have hs := scale_nonneg hb
  have hk := ha.K_nonneg
  have hv : 0 < (Fintype.card T : ℝ) := by positivity
  have hw := ha.wide p
  unfold entryCost secondCost
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul,
    sum_diag, mul_one, one_mul, mul_div_cancel₀ _ hv.ne']
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) ?_) ?_
  · exact mul_le_mul_of_nonneg_left (hw.row i) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (edge_sum hb p i)) (by positivity)) (by positivity)
  exact mul_le_mul_of_nonneg_left (hw.sum_through i) (by positivity)

theorem Budget.bound_D (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hh : |h| ≤ 1) (c : Fin N) (i : T) :
    Bound μ (fun σ => ∑ j, |D β p h c σ i j|) (secondCost β K) :=
  (Bound.sum (s := univ) (f := fun j σ => |D β p h c σ i j|) (a := entryCost β K p a i)
    fun j _ => (ha.bound_entry hb hh c i j).absolute).mono (ha.sum_entry hb i)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
