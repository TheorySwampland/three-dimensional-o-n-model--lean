module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Cutoff
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Truncation

/-! Averaging a product of two finite sections preserves its degree bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory Polynomial Finset

theorem integrated_product {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b : Ω → ℕ → ℝ} {s : Ω → ℝ} (ha : ∀ n, Continuous fun q => a q n)
    (hb : ∀ n, Continuous fun q => b q n) (hs : Continuous s) (K : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ K+K ∧ ∀ z : ℝ,
      P.eval z = ∫ q, Slope.low (a q) K z * Slope.low (b q) K z * s q ∂μ := by
  let c (n m : ℕ) (q : Ω) := a q n * b q m * s q
  let L := range (K+1)
  refine ⟨∑ n ∈ L, ∑ m ∈ L, C (∫ q, c n m q ∂μ) * X ^ (n+m), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun n hn =>
      natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).trans_le
      (Nat.add_le_add (mem_range_succ_iff.mp hn) (mem_range_succ_iff.mp hm)))
  intro z
  have hq (q : Ω) : Slope.low (a q) K z * Slope.low (b q) K z * s q =
      ∑ n ∈ L, ∑ m ∈ L, c n m q * z ^ (n+m) := by
    rw [Slope.low_eq, Slope.low_eq, sum_mul, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [pow_add]
    unfold c
    ring
  have hi (n m) : Integrable (fun q => c n m q * z ^ (n+m)) μ :=
    ((((ha n).mul (hb m)).mul hs).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, hq]
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun m _ => hi n m)]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ (fun m _ => hi n m)]
  exact sum_congr rfl fun m _ => (integral_mul_const _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
