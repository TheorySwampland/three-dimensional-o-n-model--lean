module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Variable

/-! # Passing four exponential moment bounds to the observed record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open Band

variable {A : Finset Site} {s L : ℕ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {M B : ℝ}

theorem four_terms (hB : 1 ≤ B) (a b c d : ℕ) :
    B ^ (a + b + (c + d)) ≤ (B^4)^a + (B^4)^b + ((B^4)^c + (B^4)^d) := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  let n := a + b + (c + d)
  have h (j : ℕ) (hj : n ≤ 4*j) : B^n ≤ (B^4)^j := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hB hj
  have h₁ : n ≤ 4*a ∨ n ≤ 4*b ∨ n ≤ 4*c ∨ n ≤ 4*d := by unfold n; omega
  rcases h₁ with ha | hc | he | hf
  · exact (h a ha).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
      (by positivity))
  · exact (h b hc).trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity))
      (by positivity))
  · exact (h c he).trans (le_add_of_nonneg_of_le (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  · exact (h d hf).trans (le_add_of_nonneg_of_le (by positivity)
      (le_add_of_nonneg_left (by positivity)))

theorem four_moment {ι : Type} [Fintype ι] (N : ι → Fin 2 → Bool → ℕ)
    (p : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hB : 1 ≤ B)
    (h : ∀ i b, (∑ x, (B^4) ^ N x i b * p x) ≤ M) :
    (∑ x, B ^ (∑ i, ∑ b, N x i b) * p x) ≤ 4 * M := by
  have h₁ (x : ι) :
      B ^ (∑ i, ∑ b, N x i b) * p x ≤ (∑ i, ∑ b, (B^4) ^ N x i b * p x) := by
    simp only [Fin.sum_univ_two, Fintype.sum_bool, ← add_mul]
    exact mul_le_mul_of_nonneg_right (four_terms hB _ _ _ _) (hp x)
  refine (Finset.sum_le_sum (fun x _ => h₁ x)).trans ?_
  simp only [Fin.sum_univ_two, Fintype.sum_bool, Finset.sum_add_distrib]
  exact (add_le_add (add_le_add (h 0 true) (h 1 true))
    (add_le_add (h 0 false) (h 1 false))).trans_eq (show M + M + (M + M) = 4 * M by ring)

theorem count_moment (hB : 1 ≤ B)
    (h : ∀ i b, (∑ ω : BondState A, (B^4) ^ (ends s L (record s L ω) i b).card *
      Band.weight μ ω) ≤ M) :
    (∑ ρ : BondState A, B ^ count s L ρ * mass μ s L ρ) ≤ 4 * M := by
  have hf : (∑ ρ : BondState A, B ^ count s L ρ * mass μ s L ρ) =
      ∑ ω : BondState A, B ^ count s L (record s L ω) * Band.weight μ ω := by
    conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (g := record s L)
      (fun ω _ => Finset.mem_univ (record s L ω))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [mass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω hw => by rw [(Finset.mem_filter.mp hw).2]
  rw [hf]
  exact four_moment (fun ω : BondState A => fun i b =>
    (ends s L (record s L ω) i b).card) _ (weight_nonneg μ) hB h

theorem markov (h : ∀ i b, (∑ ω : BondState A,
    ((1024:ℝ)^4) ^ (ends s L (record s L ω) i b).card *
      Band.weight μ ω) ≤ M) :
    Band.Tail μ A s L (4 * M) := by
  intro k
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm,
    Finset.mul_sum]
  refine le_trans ?_ (count_moment (by norm_num : (1:ℝ) ≤ 1024) h)
  refine (Finset.sum_le_sum (g := fun ρ => (1024:ℝ)^count s L ρ * mass μ s L ρ)
    (fun ρ hρ => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hρ).2)
      (mass_nonneg μ s L ρ))).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun ρ _ _ => mul_nonneg (by positivity) (mass_nonneg μ s L ρ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
