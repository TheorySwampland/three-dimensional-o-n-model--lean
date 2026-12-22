module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Price
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Splitting the total time at the first chain distributes every probe exactly once, either there or on the remaining chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

omit [DecidableEq I] in
theorem lag_add (w : I → ℝ≥0∞) (hr : r ≤ q) (hu : u ≤ r) :
    lag w q u = lag w q r + lag w r u := by
  rw [lag,lag,lag,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add,← ENNReal.ofReal_add (sub_nonneg.mpr (hr x)) (sub_nonneg.mpr (hu x)),
    sub_add_sub_cancel]

omit [DecidableEq I] in
theorem price_add (v : J → I → ℝ≥0∞) (S : Finset J) (hr : r ≤ q) (hu : u ≤ r) :
    price v S q u = ∑ U ∈ S.powerset, price v U q r * price v (S \ U) r u := by
  simp only [price,lag_add _ hr hu,Finset.prod_add]

def counted (b : Kernel I) (v : J → I → ℝ≥0∞) :
    ℕ → Finset J → Reading I → Reading I
  | 0, S, F => if S = ∅ then F else 0
  | k+1, S, F => fun q => ∑ U ∈ S.powerset, act (assigned v U b) (counted b v k (S \ U) F) q

theorem counted_measurable (b : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ)
    (S : Finset J) (hf : Measurable F) : Measurable (counted b v k S F) := by
  induction k generalizing S with
  | zero => rw [counted];split;exact hf;exact measurable_const
  | succ k ih =>
    rw [counted]
    exact Finset.measurable_fun_sum _ fun U _ => measurable_act _ (ih _)

theorem counted_empty (b : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ) (F : Reading I) :
    counted b v k ∅ F = iterate b k F := by
  induction k with
  | zero => simp [counted,iterate]
  | succ k ih => simp [counted,assigned,ih,iterate]

theorem counted_eq (b : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ) (S : Finset J)
    (hf : Measurable F) (hq : 0 ≤ q) :
    counted b v k S F q = iterate b k (fun r => price v S q r * F r) q := by
  induction k generalizing S q with
  | zero =>
    by_cases hs : S = ∅
    · simp [hs,counted_empty,iterate,price]
    obtain ⟨j,hj⟩ := Finset.ne_empty_iff_nonempty.mp hs
    simp only [counted,iterate,price,Finset.prod_eq_zero (f := fun j => lag (v j) q q) hj (show lag (v j) q q = 0 by simp [lag]),
      zero_mul,ite_eq_right hs,Pi.zero_apply]
  | succ k ih =>
    let H (U : Finset J) (r : I → ℝ) := price v U q r * counted b v k (S \ U) F r
    have hh (U) : Measurable (H U) :=
      (measurable_price _ _ _).mul (counted_measurable _ _ _ _ hf)
    rw [counted,iterate]
    simp_rw [assigned_eq v _ b (counted_measurable b v k _ hf)]
    rw [← act_sum b S.powerset (f := H) (fun U _ => hh U)]
    apply congr b hq
    intro r hr hu
    let G := fun (U : Finset J) u => price v U q r * (price v (S \ U) r u * F u)
    have hm (U) : Measurable (fun u => price v (S \ U) r u * F u) :=
      (measurable_price _ _ _).mul hf
    have ht : iterate b k (fun u => price v S q u * F u) r =
        iterate b k (fun u => ∑ U ∈ S.powerset, G U u) r := by
      apply iterate_congr _ _ hr
      intro u _ h
      rw [price_add v S hu h,Finset.sum_mul]
      simp only [G,mul_assoc]
    rw [ht,iterate_sum _ _ _ (f := G) fun U _ => (hm U).const_mul _]
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold H
    rw [ih _ hr]
    exact (iterate_scale b k (hm U) _ r).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
