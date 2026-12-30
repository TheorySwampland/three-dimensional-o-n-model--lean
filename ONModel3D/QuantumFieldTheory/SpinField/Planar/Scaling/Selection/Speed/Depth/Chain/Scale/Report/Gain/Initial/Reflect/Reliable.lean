module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convert the two directions of the full logarithmic estimate
into small contrast or a lower bound of prescribed sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Meet Real

/-- Each sign is needed only where the law paying for it has at
least a third of the combined mass. -/
structure Reliable (p q S t : ℝ) : Prop where
  left : q ≤ 2*p → log (p/q) - S ≤ t
  right : p ≤ 2*q → -(log (p/q) - S) ≤ t

variable {p q S t u : ℝ}

theorem Reliable.swap (h : Reliable p q S t) : Reliable q p (-S) t := by
  constructor
  · intro he
    rw [← inv_div, log_inv, neg_sub_neg]
    linarith only [h.right he]
  intro he
  rw [← inv_div, log_inv, neg_sub_neg]
  linarith only [h.left he]

theorem Reliable.mono (h : Reliable p q S t) (ht : t ≤ u) : Reliable p q S u :=
  ⟨fun hq => (h.left hq).trans ht, fun hp => (h.right hp).trans ht⟩

private theorem contrast_swap (p q : ℝ) : contrast q p = -contrast p q := by
  unfold contrast
  rw [← neg_div, neg_sub, add_comm]

private theorem bound_log (hp : 0 < p) (hq : 0 < q) (h : q ≤ p) :
    contrast p q ≤ log (p/q) := by
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos hp hq))
  rw [inv_div, ← div_self hp.ne', ← sub_div]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) hp (le_add_of_nonneg_right hq.le)

theorem Reliable.small (h : Reliable p q S t) (hp : 0 < p) (hq : 0 < q) :
    |contrast p q| ≤ |S| + t := by
  have h₁ (p q S : ℝ) (h : Reliable p q S t) (hp : 0 < p) (hq : 0 < q) (he : q ≤ p) :
      |contrast p q| ≤ |S| + t := by
    rw [abs_of_nonneg (show 0 ≤ contrast p q from div_nonneg (sub_nonneg.mpr he) (add_pos hp hq).le)]
    refine (bound_log hp hq he).trans ?_
    linarith only [h.left (by linarith only [he,hp]), le_abs_self S]
  rcases le_total q p with he | he
  · exact h₁ p q S h hp hq he
  have hz := h₁ q p (-S) h.swap hq hp he
  rwa [contrast_swap, abs_neg, abs_neg] at hz

theorem Reliable.large (h : Reliable p q S t) (hp : 0 < p) (hq : 0 < q)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : u + t ≤ S) :
    u / 3 ≤ contrast p q := by
  rw [contrast, le_div_iff₀ (add_pos hp hq)]
  rcases le_total p (2*q) with he | he
  · have hl := Real.log_le_sub_one_of_pos (div_pos hp hq)
    have hm : u + 1 ≤ p/q := by linarith only [h.right he, hs, hl]
    rw [le_div_iff₀ hq] at hm
    linarith only [mul_le_mul_of_nonneg_left he hu, hm]
  linarith only [mul_le_mul_of_nonneg_right hu' (add_pos hp hq).le, he]

theorem Reliable.oriented (h : Reliable p q S t) (hp : 0 < p) (hq : 0 < q)
    (s : Bool) (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : u + t ≤ orient s S) :
    u / 3 ≤ orient s (contrast p q) := by
  cases s
  · exact (h.swap.large hq hp hu hu' hs).trans_eq (contrast_swap p q)
  exact h.large hp hq hu hu' hs

theorem Reliable.weighted (h : Reliable p q S t) (hp : 0 < p) (hq : 0 < q)
    (s : Bool) (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : u + t ≤ orient s S) :
    u / 3 * (p + q) ≤ orient s (p - q) := by
  have he := h.oriented hp hq s hu hu' hs
  exact (le_div_iff₀ (add_pos hp hq)).mp (by
    cases s
    · simpa only [orient, Bool.false_eq_true, ite_false, contrast, neg_div] using he
    exact he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
