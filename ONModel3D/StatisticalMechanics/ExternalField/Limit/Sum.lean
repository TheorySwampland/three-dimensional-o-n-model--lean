module

public import ONModel3D.StatisticalMechanics.ExternalField.Model
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! An exponential of the graph distance is summable over the cubic lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit

theorem summable_exp_abs {c : ℝ} (hc : 0 < c) : Summable fun n : ℤ => Real.exp (-(c * |(n:ℝ)|)) := by
  have h1 : Summable fun n : ℕ => Real.exp (-(c * |((n:ℤ):ℝ)|)) := by
    have h2 := summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hc))
    refine h2.congr fun n => ?_
    rw [← Real.exp_natCast_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    congr 1
    ring
  refine Summable.of_nat_of_neg h1 (h1.congr fun n => ?_)
  rw [Int.cast_neg, abs_neg]

theorem summable_exp_length {c : ℝ} (hc : 0 < c) :
    Summable fun x : Site => Real.exp (-(c * length x)) := by
  classical
  let g (n : ℤ) := Real.exp (-(c * |(n:ℝ)|))
  have hg := summable_exp_abs hc
  have he (x : Site) : Real.exp (-(c * length x)) = ∏ i, g (x i) := by
    rw [← Real.exp_sum, length, Finset.mul_sum, Finset.sum_neg_distrib]
  refine summable_of_sum_le (c := ∏ _i : Fin 3, ∑' n, g n) (fun x => (Real.exp_pos _).le) fun T => ?_
  simp only [he]
  let t (i : Fin 3) : Finset ℤ := T.image fun x => x i
  have hs : T ⊆ Fintype.piFinset t := fun x hx =>
    Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ =>
    Finset.prod_nonneg fun i _ => (Real.exp_pos _).le).trans ?_
  rw [← Finset.prod_univ_sum t (fun _ n => g n)]
  exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => (Real.exp_pos _).le)
    fun i _ => hg.sum_le_tsum (t i) fun n _ => (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit
end
