module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Entropy

/-! An exponential-moment test pays for every predicted mean square at once.
See center/probe.md, section 高频试验与自举. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Channel

variable {Ω κ ι T : Type} [TopologicalSpace Ω] [Fintype κ] [Fintype ι] [Fintype T]
  (C : Channel Ω κ) (B : Channel Ω ι) (E : Expectation Ω)
  (G : T → Ω → ℝ) (score : T → ι → ℝ) {l L : ℝ}

/-- The variational inequality for a linear score, minus its quadratic cost. -/
theorem linear_test (hb : ∀ t, ∑ j, B.mass E j * score t j = l * E (G t))
    (he : ∀ w : T → ℝ, ∑ j, B.ref j * Real.exp (∑ t, w t * score t j) ≤
      Real.exp (L * ∑ t, w t ^ 2)) (w : T → ℝ) :
    ∑ t, w t * (l * E (G t)) - L * ∑ t, w t ^ 2 ≤ B.entropy E := by
  let ψ (j : ι) := (∑ t, w t * score t j) - L * ∑ t, w t ^ 2
  have hψ : ∑ j, B.ref j * Real.exp (ψ j) ≤ 1 := by
    simp only [ψ, Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div]
    exact (div_le_one (Real.exp_pos _)).mpr (he w)
  refine le_trans (le_of_eq ?_) (B.variation E hψ)
  simp only [ψ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, B.mass_sum, one_mul]
  congr 1
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by
    rw [← hb t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem quadratic_test (hL : 0 < L)
    (hb : ∀ t, ∑ j, B.mass E j * score t j = l * E (G t))
    (he : ∀ w : T → ℝ, ∑ j, B.ref j * Real.exp (∑ t, w t * score t j) ≤
      Real.exp (L * ∑ t, w t ^ 2)) :
    l ^ 2 * ∑ t, E (G t) ^ 2 ≤ 4 * L * B.entropy E := by
  let w (t : T) := l * E (G t) / (2 * L)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (B.linear_test E G score hb he w)
    (by positivity : 0 ≤ 4 * L))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp [w]
  field_simp
  ring

theorem gain_test (hL : 0 < L)
    (hb : ∀ P : Expectation Ω, ∀ t, ∑ j, B.mass P j * score t j = l * P (G t))
    (he : ∀ w : T → ℝ, ∑ j, B.ref j * Real.exp (∑ t, w t * score t j) ≤
      Real.exp (L * ∑ t, w t ^ 2)) :
    l ^ 2 * ∑ t, C.gain E (G t) ≤ 4 * L * (C.tensor B).entropy E := by
  rw [tensor_entropy]
  have h : 0 ≤ 4 * L := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (C.entropy_nonneg E)) h)
  unfold gain
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, mul_left_comm (4 * L)]
  exact mul_le_mul_of_nonneg_left (B.quadratic_test _ G score hL (hb _) he) (C.mass_pos E i).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Channel
end
