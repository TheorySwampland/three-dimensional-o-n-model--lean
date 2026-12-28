module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum.Integral

/-! Sum over all locations of the marks without a separation condition.
The endpoint is kept fixed, so the result still contains its mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum

open MeasureTheory NonGaussian Bridge Relative
open StatisticalMechanics.Susceptibility.Average Trail Component

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (R : Rotor V E) (P : Site → V) (A : Finset Site)

omit [DecidableEq V] [Fintype V] in
theorem tuple_sum (k : ℕ) :
    (∑ a : Fin k → ↥A, ((List.ofFn fun i => P (a i)).map time).prod) =
      (∑ x ∈ A, time (P x)) ^ k := by
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  rw [← Finset.sum_coe_sort A,← Fin.prod_const,
    Fintype.prod_sum (fun _ : Fin k => fun x : ↥A => time (P x))]

theorem sum_between (x y : V) (k : ℕ) {F : Weight V} (hF : 0 ≤ F) :
    (∑ a : Fin k → ↥A, between R x (List.ofFn fun i => P (a i)) y F) ≤
      line R.base x y ((∑ i ∈ A, time (P i))^k * F) := by
  rw [← tuple_sum,Finset.sum_mul,map_sum]
  exact Finset.sum_le_sum fun _ _ => between_le R _ _ _ hF

theorem line_power (x y : V) (k : ℕ) :
    line R.base x y ((∑ i ∈ A, time (P i))^k * partition (erase R)) full /
      (erase R).Z 1 =
    (clock P).power (Marked.law R.base 1 x y) A k := by
  have hT := Finset.sum_nonneg (s := A) (fun i _ => time_nonneg (P i))
  have hp := pow_nonneg hT k
  refine (read_line R x y full hp).trans ?_
  apply integral_congr_ae
  filter_upwards [Marked.law_bound R.base x y (q := 1) zero_le_one] with h hh
  rw [lift_apply _ hh.1 hh.2,ContinuousMap.pow_apply,ContinuousMap.sum_apply]
  simp only [Clock.spent,clock,Occupation.time_eq hh.1 hh.2]
  rfl

theorem between_power (x y : V) (k : ℕ) :
    (∑ a : Fin k → ↥A, between (erase R) x (List.ofFn fun i => P (a i)) y
      (partition (erase R)) full / (erase R).Z 1) ≤
    (clock P).power (Marked.law R.base 1 x y) A k := by
  rw [← line_power,← Finset.sum_div,← ContinuousMap.sum_apply]
  exact div_le_div_of_nonneg_right (sum_between (erase R) P A x y k
    (partition_nonneg (erase R)) full) ((erase R).Z_pos 1).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum
