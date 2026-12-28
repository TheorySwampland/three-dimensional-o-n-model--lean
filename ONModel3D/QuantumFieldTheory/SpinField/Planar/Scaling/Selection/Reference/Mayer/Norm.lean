module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Difference
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The weighted absolute sum of the coefficients on the Boolean
lattice of subfamilies. Repeated occurrences of the same polymer are
summed into its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer

open Gas (difference)
open Finset
open scoped Classical

variable {I J : Type*} {s t : Finset I} {r : I → ℝ}
    {f g : Finset I → ℂ}

def weight (r : I → ℝ) (t : Finset I) := ∏ i ∈ t, r i

def mass (r : I → ℝ) (s : Finset I) (f : Finset I → ℂ) :=
  ∑ t ∈ s.powerset, weight r t * ‖difference f t‖

theorem one_le (hr : ∀ i, 1 ≤ r i) (t : Finset I) : 1 ≤ weight r t :=
  one_le_prod₀ fun i _ => hr i

theorem nonnegative (hr : ∀ i, 1 ≤ r i) (t : Finset I) : 0 ≤ weight r t :=
  zero_le_one.trans (one_le hr t)

theorem nonneg (hr : ∀ i, 1 ≤ r i) (s : Finset I) (f : Finset I → ℂ) :
    0 ≤ mass r s f :=
  sum_nonneg fun t _ => mul_nonneg (nonnegative hr t) (norm_nonneg _)

theorem coefficient_eq (h : ∀ v ⊆ t, f v = g v) : difference f t = difference g t :=
  sum_congr rfl fun v hv => by rw [h _ (mem_powerset.mp hv)]

theorem congr (h : ∀ v ⊆ s, f v = g v) : mass r s f = mass r s g := by
  refine sum_congr rfl fun t ht => ?_
  rw [coefficient_eq (f := f) (g := g) (t := t) (fun v hv => h v (hv.trans (mem_powerset.mp ht)))]

theorem eval (hr : ∀ i, 1 ≤ r i) (ht : t ⊆ s) : ‖f t‖ ≤ mass r s f := by
  calc
    _ = ‖∑ u ∈ t.powerset, difference f u‖ := by rw [Gas.difference.total]
    _ ≤ ∑ u ∈ t.powerset, ‖difference f u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ t.powerset, weight r u * ‖difference f u‖ :=
      sum_le_sum fun u _ => le_mul_of_one_le_left (norm_nonneg _) (one_le hr u)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr ht)
      (fun u _ _ => mul_nonneg (nonnegative hr u) (norm_nonneg _))

theorem coefficient_sum (K : Finset J) (F : J → Finset I → ℂ) (t : Finset I) :
    difference (fun v => ∑ j ∈ K, F j v) t = ∑ j ∈ K, difference (F j) t := by
  unfold difference
  simp only [mul_sum]
  rw [sum_comm]

theorem mass_sum (hr : ∀ i, 1 ≤ r i) (s : Finset I) (K : Finset J) (F : J → Finset I → ℂ) :
    mass r s (fun v => ∑ j ∈ K, F j v) ≤ ∑ j ∈ K, mass r s (F j) := by
  unfold mass
  rw [sum_comm (s := K)]
  refine sum_le_sum fun t _ => ?_
  rw [coefficient_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (nonnegative hr t)

theorem mass_const_mul (r : I → ℝ) (s : Finset I) (f : Finset I → ℂ) (c : ℂ) :
    mass r s (fun t => c * f t) = ‖c‖ * mass r s f := by
  have he (t) : difference (fun v => c * f v) t = c * difference f t := by
    rw [difference, difference, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold mass
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [he, norm_mul, mul_left_comm]

theorem mass_neg (r : I → ℝ) (s : Finset I) (f : Finset I → ℂ) :
    mass r s (fun t => -f t) = mass r s f := by
  simpa only [neg_one_mul, norm_neg, norm_one, one_mul] using mass_const_mul r s f (-1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Mayer
