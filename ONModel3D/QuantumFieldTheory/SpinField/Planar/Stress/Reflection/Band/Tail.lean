module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Union

/-! Exponential tails of the number of active components pay for the endpoint choices and mergers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

variable {A : Finset Site} {s L : ℕ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {C δ : ℝ}

/-- Tail under the unconditioned law of the two end records. -/
def Tail (μ : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site)
    (s L : ℕ) (C : ℝ) : Prop :=
  ∀ k : ℕ, (∑ ρ : BondState A with k ≤ count s L ρ, mass μ s L ρ) ≤
    C * (1 / 1024 : ℝ) ^ k

theorem toll_nonneg (k : ℕ) : 0 ≤ toll k := by unfold toll; positivity

theorem toll_le (k : ℕ) : toll k ≤ 512 ^ k := by
  have hk : (k : ℝ) ≤ 2 ^ k :=
    by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  unfold toll
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk 8)
    (by positivity : (0 : ℝ) ≤ 2 ^ k)).trans_eq ?_
  rw [← pow_mul, mul_comm k 8, pow_mul, ← mul_pow]
  norm_num

theorem Tail.weighted (h : Tail μ A s L C) (hC : 0 ≤ C) :
    (∑ ρ : BondState A, toll (count s L ρ) * mass μ s L ρ) ≤ 2 * C := by
  let N := (Finset.univ : Finset (BondState A)).sup (count s L) + 1
  have hn (ρ : BondState A) (_ : ρ ∈ Finset.univ) : count s L ρ ∈ Finset.range N :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := count s L) (Finset.mem_univ ρ)))
  rw [← Finset.sum_fiberwise_of_maps_to (g := count s L) hn, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le N) hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have he : (∑ ρ : BondState A with count s L ρ = k, mass μ s L ρ) ≤
      C * (1 / 1024 : ℝ) ^ k := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ρ _ _ => mass_nonneg μ s L ρ)).trans (h k)
    intro ρ hρ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hρ).2.ge⟩
  refine le_trans (Finset.sum_le_sum (g := fun ρ => (512 : ℝ) ^ k * mass μ s L ρ)
    (fun ρ hρ => mul_le_mul_of_nonneg_right
      ((toll_le _).trans_eq (congrArg ((512 : ℝ) ^ ·) (Finset.mem_filter.mp hρ).2))
      (mass_nonneg μ s L ρ))) ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← mul_pow]
  norm_num

open Classical in
theorem PairEstimate.of_tail (h : PairEstimate μ A s L δ)
    (ht : Tail μ A s L C) (hC : 0 ≤ C) (hs : 1 ≤ s) (hL : 64 * s ≤ L) :
    (∑ ω : BondState A with Bad s L ω, weight μ ω) ≤ 2 * C * δ ^ 4 := by
  classical
  exact (h.bound hs hL).trans (mul_le_mul_of_nonneg_right (ht.weighted hC) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
