module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Factor
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Product

/-! Absolute convergence of the oscillator majorant for every positive
aspect ratio, before or after selecting momenta. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Finset

variable (N : ℕ)

theorem weight_sum {r : ℝ} (hr : 0 < r) (k : Mode) (t : Finset ℕ) :
    ∑ n ∈ t, weight N r k n ≤ 1 + excess N r k := by
  have hp : 0 ∈ insert 0 t := mem_insert_self _ _
  refine (sum_le_sum_of_subset_of_nonneg (subset_insert 0 t)
    (fun n _ _ => weight_nonneg N r k n)).trans ?_
  rw [← sum_erase_add _ _ hp, weight_zero, add_comm]
  refine add_le_add_right ?_ 1
  refine (sum_le_sum fun n h => weight_le N hr k (ne_of_mem_erase h)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((series_summable N hr).sum_le_tsum _ fun n _ => series_nonneg N r n)
    (Real.exp_pos _).le

theorem summable_real {r : ℝ} (hr : 0 < r) :
    Summable (fun a : Occupation => envelope N a * Real.exp (-r * frequency a)) :=
  (summable_product (weight_nonneg N r) (weight_zero N r)
    (excess_summable N hr) (excess_nonneg N r) (weight_sum N hr)).congr (weight_prod N r)

theorem summable {r : ℕ} (hr : 0 < r) :
    Summable (fun a : Occupation => envelope N a * Real.exp (-(r : ℝ) * frequency a)) :=
  summable_real N (Nat.cast_pos.mpr hr)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
