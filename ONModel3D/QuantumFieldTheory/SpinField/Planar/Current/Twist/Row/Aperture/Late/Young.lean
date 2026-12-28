module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Atom

/-! A wordwise quadratic bound for selected visits. The denominator has one extra slot for the second primitive in case the two selected labels agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Record.Contact (spendAt)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]

def test (T : Finset I) (c : I → ℝ≥0∞) (F : Reading I) : Reading I :=
  fun r => ∑ x ∈ T, c x * spend x 1 F r

omit [Fintype I] [DecidableEq I] in
theorem measurable_test (T : Finset I) (c : I → ℝ≥0∞) {F : Reading I}
    (hf : Measurable F) : Measurable (test T c F) :=
  Finset.measurable_sum _ fun x _ => (measurable_spend x 1 hf).const_mul _

omit [Fintype I] [DecidableEq I] in
theorem test_eq (T : Finset I) (c : I → ℝ≥0∞) (F : Reading I) (r : I → ℝ) :
    test T c F r = (∑ x ∈ T, c x * spendAt x r) * F r := by
  simp only [test,Finset.sum_mul,spendAt,spend,mul_assoc]

variable (g : Bridge.Graph I E) (a b : I) (w : List I) (T : Finset I)
  (c : I → ℝ≥0∞) (p : I → ℕ)

theorem fee_test {F : Reading I} (hf : Measurable F) :
    fee g a b w (test T c F) = ∑ x ∈ T, c x * fee g a b w (spend x 1 F) := by
  unfold test
  rw [fee_sum g a b w T (fun x r => c x * spend x 1 F r)
    (fun x => (measurable_spend x 1 hf).const_mul _)]
  exact Finset.sum_congr rfl fun x _ => fee_scale g a b w (measurable_spend _ _ hf) _

theorem fee_square {F : Reading I} (hf : Measurable F) (d : ℝ≥0∞) :
    d * fee g a b w (test T c F) ≤
      d^2 * fee g a b w F +
        ∑ x ∈ T, ∑ y ∈ T, c x * (c y * fee g a b w (spend y 1 (spend x 1 F))) := by
  have he : fee g a b w (test T c (test T c F)) =
      ∑ x ∈ T, ∑ y ∈ T, c x * (c y * fee g a b w (spend y 1 (spend x 1 F))) := by
    rw [fee_test g a b w T c (measurable_test _ _ hf)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : spend x 1 (test T c F) = test T c (spend x 1 F) := by
      funext r
      rw [test_eq,spend,spend,test_eq,mul_left_comm]
    rw [hx,fee_test g a b w T c (measurable_spend _ _ hf),Finset.mul_sum]
  rw [← he,← fee_scale g a b w (measurable_test _ _ hf),← fee_scale g a b w hf,
    ← fee_add g a b w (hf.const_mul _)]
  refine fee_mono g a b w fun r _ _ => ?_
  simp only [test_eq,← mul_assoc,← add_mul]
  refine mul_le_mul_left ?_ _
  rw [sq]
  rcases le_total (∑ x ∈ T, c x * spendAt x r) d with h|h
  · exact (mul_le_mul_right h d).trans le_self_add
  exact (mul_le_mul_left h _).trans le_add_self

def share (x : I) : ℝ≥0∞ := (p x : ℝ≥0∞) / ((w.count x + 1 : ℕ) : ℝ≥0∞)

omit [Fintype I] in
theorem share_eq (x : I) :
    share w p x * ((w.count x + 1 : ℕ) : ℝ≥0∞) = p x :=
  ENNReal.div_mul_cancel (by simp) (by simp)

omit [Fintype I] in
theorem share_first {x : I} (h : p x ≤ w.count x) :
    (p x : ℝ≥0∞) ≤ 2 * (share w p x * (w.count x : ℝ≥0∞)) := by
  rcases Nat.eq_zero_or_pos (w.count x) with he|hp
  · rw [show p x = 0 by omega,Nat.cast_zero]
    exact zero_le
  rw [mul_left_comm,← share_eq w p x]
  exact mul_le_mul_right (by exact_mod_cast (show w.count x + 1 ≤ 2 * w.count x by omega)) _

omit [Fintype I] in
theorem share_next (x y : I) :
    share w p x * ((y::w).count x : ℝ≥0∞) ≤ p x := by
  refine le_trans ?_ (share_eq w p x).le
  refine mul_le_mul_right (Nat.cast_le.mpr ?_) _
  by_cases h : y=x
  · simp [h]
  rw [List.count_cons_of_ne h]
  omega

theorem test_bound (hp : ∀ x ∈ T, p x ≤ w.count x) (d : ℝ≥0∞) :
    d * (∑ x ∈ T, p x * atom g a b w [x]) ≤
      2 * (d^2 * ordinary g 1 a b w +
        ∑ x ∈ T, ∑ y ∈ T, ((p x:ℝ≥0∞) * p y) * atom g a b w [x,y]) := by
  have hs := fee_square g a b w T (share w p) (measurable_Z g) d
  rw [fee_nil,fee_test g a b w _ _ (measurable_Z g)] at hs
  refine le_trans ?_ ((mul_le_mul_right hs 2).trans ?_)
  · rw [mul_left_comm 2 d]
    refine mul_le_mul_right ?_ d
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [fee_single,← mul_assoc (share w p x),← mul_assoc]
    exact mul_le_mul_left (share_first w p (hp x hx)) _
  refine mul_le_mul_right (add_le_add le_rfl (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => ?_)) _
  rw [fee_pair]
  have hy : share w p y * (w.count y : ℝ≥0∞) ≤ p y :=
    (mul_le_mul_right (Nat.cast_le.mpr (Nat.le_succ _)) _).trans (share_eq w p y).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (mul_le_mul' (share_next w p x y) hy) _)
  ac_rfl

theorem ordered_bound (P : I → List I → Prop) (d : ℝ≥0∞) :
    d * (∑ x ∈ T, tally x (P x) w * atom g a b w [x]) ≤
      2 * (d^2 * ordinary g 1 a b w +
        2 * ∑ x ∈ T, ∑ y ∈ T, ordered x y (P y) w * atom g a b w [x,y]) := by
  refine (test_bound g a b w T (fun x => tally x (P x) w)
    (fun x _ => tally_le x (P x) w) d).trans ?_
  refine mul_le_mul_right (add_le_add le_rfl ?_) _
  rw [two_mul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [atom_comm g a b w y x,← add_mul,← Nat.cast_mul,← Nat.cast_add]
  exact mul_le_mul_left (Nat.cast_le.mpr (tally_pair x y (P x) (P y) w)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
