module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A defect in a product with independent nonnegative increments.
The lower bound from singleton terms pays for the cross term when
one adds a fresh factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset

variable {ι : Type} [DecidableEq ι]

private theorem charge (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (T : Finset ι) :
    1 + ∑ i ∈ T, r i ≤ ∏ i ∈ T, (1+r i) ∧
    (2 - ∑ i ∈ T, r i/(1+r i)) * (∏ i ∈ T, (1+r i)) ≤ 2 + ∑ i ∈ T, r i := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_insert hi,prod_insert hi,sum_insert hi]
    let P := ∏ j ∈ T, (1+r j)
    let V := ∑ j ∈ T, r j
    let A := ∑ j ∈ T, r j/(1+r j)
    have hp : 0 ≤ V := sum_nonneg fun j _ => hr j
    have hv := mul_le_mul_of_nonneg_left ih.1 (hr i)
    have hm := mul_le_mul_of_nonneg_left ih.2 (add_nonneg zero_le_one (hr i))
    constructor
    · linarith only [ih.1,hv,mul_nonneg (hr i) hp]
    rw [show (2-(r i/(1+r i)+A))*((1+r i)*P) =
        (1+r i)*((2-A)*P)-r i*P by
      rw [show 2-(r i/(1+r i)+A) = 2-A-r i/(1+r i) by ring,sub_mul,← mul_assoc (r i / _),
        div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg zero_lt_one (hr i)).ne']
      ring]
    linarith only [hv,hm]

theorem increments {B F k : ι → ℝ} (hB : ∀ i, 0 ≤ B i) (hF : ∀ i, 1 ≤ F i)
    (hk : ∀ i, 0 ≤ k i) (T : Finset ι) :
    (2-∑ i ∈ T, k i / (F i+k i)) * (∏ i ∈ T, B i * (F i+k i)) ≤
      (2+∑ i ∈ T, k i) * (∏ i ∈ T, B i * F i) := by
  let r := fun i => k i / F i
  have hp (i) := zero_lt_one.trans_le (hF i)
  have hr (i) : 0 ≤ r i := div_nonneg (hk i) (hp i).le
  have he (i) : 1+r i = (F i+k i)/F i := by
    unfold r
    rw [← div_self (hp i).ne',← add_div]
  have hi (i) : r i / (1+r i) = k i / (F i+k i) := by
    rw [he]
    unfold r
    rw [div_div_div_cancel_right₀ (hp i).ne']
  have hm (i) : (1+r i)*(B i*F i) = B i*(F i+k i) := by
    rw [he,mul_left_comm,div_mul_cancel₀ _ (hp i).ne']
  have h := mul_le_mul_of_nonneg_right (charge r hr T).2
    (prod_nonneg (s := T) (fun i _ => mul_nonneg (hB i) (hp i).le))
  rw [mul_assoc,← prod_mul_distrib] at h
  simp only [hi,hm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (sum_le_sum fun i _ => div_le_self (hk i) (hF i))) (prod_nonneg fun i _ =>
      mul_nonneg (hB i) (hp i).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
end
