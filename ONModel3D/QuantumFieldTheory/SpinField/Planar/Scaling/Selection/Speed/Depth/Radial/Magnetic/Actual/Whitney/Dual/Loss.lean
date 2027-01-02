module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A prescribed moment of the symmetric likelihood contrast prices every discarded increment, under either true law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual

open Filter Finset Reference
open Meet.Reading (positive project record)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Chain.Scale.Report.Gain (mean_lift)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment Image expect_bound)
open Reverse (Test lift lift_lift normAt normAt_bound normAt_lift normAt_power normAt_nonneg)
open Update (average average_apply)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    {n s k a : ℕ} {B C D : ℝ}

open Chain.Scale.Report (distance distance_nonneg moment_le)
open Chain.Scale.Report.Gain.Interior (sharp good discarded discarded_moment)
open Meet (contrast)

variable {d : ℕ} {y : ℝ}

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem record_flip (p q : Letters A) (S : Finset Site) (k : ℕ) :
    (record p q S).moment k = (record q p S).moment k := by
  have he (a b : ℝ) : |contrast a b| = |contrast b a| := by
    rw [contrast,contrast,abs_div,abs_div,add_comm a b,abs_sub_comm]
  change (∑ x, (entries p S x + entries q S x)/2 *
    |contrast (entries p S x) (entries q S x)|^k) =
    ∑ x, (entries q S x + entries p S x)/2 * |contrast (entries q S x) (entries p S x)|^k
  exact sum_congr rfl fun x _ => by rw [add_comm (entries p S x),he]

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem distance_flip (k a : ℕ) (p q : Letters A) :
    Chain.Scale.Report.distance k a p q = Chain.Scale.Report.distance k a q p := by
  unfold Chain.Scale.Report.distance
  simp_rw [record_flip p q]

omit [Nonempty A] in
include hp in
theorem lost (hk : 0 < k) (hd : 0 < d) (h : Chain.Scale.Report.distance (d*k) a p q ≤ y)
    {f : Test A n} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    normAt p k (gate q p n f-f) ≤ B*(2*(3*((1+(n:ℝ))^a*y))^d) := by
  let r := (1+(n:ℝ))^a * y
  have hr := (distance_nonneg (d*k) a p q).trans h
  have hr' : 0 ≤ r := by unfold r; positivity
  have hm := (moment_le (Nat.mul_pos hd hk) a p q n).trans
    (pow_le_pow_left₀ (mul_nonneg (by positivity) (distance_nonneg ..))
      (mul_le_mul_of_nonneg_left h (by positivity)) _)
  have ht := discarded_moment (p := q) hp (box n) (d*k)
  rw [record_flip] at ht
  have hv : (table p hp (box n)).mean (discarded q p (box n)) ≤
      (2*(3*r)^d)^k := by
    refine (ht.trans (mul_le_mul_of_nonneg_left hm (by positivity))).trans ?_
    change 2 * 3^(d*k) * r^(d*k) ≤ _
    rw [mul_pow (2:ℝ),← pow_mul,mul_pow (3:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_self_pow₀ one_le_two hk.ne') (by positivity)) (pow_nonneg hr' _)
  refine (pow_le_pow_iff_left₀ (normAt_nonneg ..) (mul_nonneg hB
    (mul_nonneg zero_le_two (pow_nonneg (mul_nonneg (by norm_num) hr') d))) hk.ne').mp ?_
  rw [normAt_power hp hk,mul_pow B]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (pow_nonneg hB k))
  rw [← UniqueCFT.Report.Law.mean_const_mul]
  refine UniqueCFT.Report.Law.mean_mono _ fun x => ?_
  change |sharp q p (box n) f x - f x|^k ≤ _
  by_cases hx : Chain.Scale.Report.Gain.Interior.good q p (box n) x
  · simp [sharp,discarded,hx,hk.ne']
  simpa only [sharp,discarded,ite_eq_right hx,zero_sub,abs_neg,mul_one] using
    pow_le_pow_left₀ (abs_nonneg _) (hf x) k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual
end
