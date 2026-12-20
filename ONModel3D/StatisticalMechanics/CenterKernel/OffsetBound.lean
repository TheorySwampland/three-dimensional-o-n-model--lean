module

public import ONModel3D.StatisticalMechanics.CenterKernel.Dual
public import ONModel3D.StatisticalMechanics.CenterKernel.Mirror
public import ONModel3D.StatisticalMechanics.CenterKernel.Shift

/-! A single central offset detects both comparisons of free columns,
center-plane/record.md, lines 70–79. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory LayerChain

variable {N : ℕ+} {S : Finset Site} {β : ℝ}

theorem offset_le (hβ : 0 ≤ β) {k : Fin 3} {L : ℕ} (hL : 1 ≤ L) (m : Mode)
    (hS : S ⊆ face k L) (F G : C(Pattern N S,ℝ)) (ω τ : SpinConfiguration N) :
    |offset k F G (volumeLaw β (box L) 0 ω)| ≤
      (2 * ‖pair k 0 F G‖ + 2 * ‖pair k 0 G F‖ + 1) * windowTV (region k L m 1)
        (volumeLaw β (first k L) 0 ω) (volumeLaw β (other k L m) 0 τ) := by
  have ht (U V : C(Pattern N S,ℝ)) := test_le_tv (region k L m 1)
    (volumeLaw β (first k L) 0 ω) (volumeLaw β (other k L m) 0 τ)
    (pair k 0 U V) (pair_one hL m hS U V)
  have hn : 0 ≤ windowTV (region k L m 1) (volumeLaw β (first k L) 0 ω)
      (volumeLaw β (other k L m) 0 τ) := div_nonneg tvDist_nonneg (by norm_num)
  rw [← first_eq k L, offset, abs_sub_comm, add_mul, add_mul, one_mul]
  refine le_add_of_le_of_nonneg ((abs_sub_le _ _ _).trans (add_le_add (ht F G) ?_)) hn
  cases m with
  | one =>
    rw [integral_first_swap hβ hL hS F G ω, integral_one_swap hβ hL hS F G τ, abs_sub_comm]
    exact ht G F
  | both =>
    rw [integral_both hβ hL hS F G ω τ, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hn

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
