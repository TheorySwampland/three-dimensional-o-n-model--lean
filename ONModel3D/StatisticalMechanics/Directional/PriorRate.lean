module

public import ONModel3D.StatisticalMechanics.Directional.Local
import Mathlib.Tactic.Ring

/-! Compare the conditional density at a site with the single-site record
prior, ising-ii/random.md, line 112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

def base (w : M.Letter) (s : Spin N) : ℝ :=
  M.prob s w / ∫ t, M.prob t w ∂sphereLaw N

theorem integral_prob_pos (w : M.Letter) : 0 < ∫ t, M.prob t w ∂sphereLaw N := by
  rw [integral_pos_iff_support_of_nonneg (fun t => (M.prob_pos t w).le)
    ((M.continuous_prob w).integrable_of_hasCompactSupport (.of_compactSpace _)),
    Set.eq_univ_of_forall (s := Function.support (fun t => M.prob t w))
      (fun t => (M.prob_pos t w).ne'), measure_univ]
  exact zero_lt_one

theorem base_pos (w : M.Letter) (s : Spin N) : 0 < M.base w s :=
  div_pos (M.prob_pos s w) (M.integral_prob_pos w)

theorem localValue_mem (hb : 0 ≤ β) (U : Finset Site) (z : M.Record) (b : Boundary N)
    (i : Site) (s : Spin N) (τ : SpinConfiguration N) :
    M.localValue U z b i s τ ∈ Set.Icc (Real.exp (-(12*β)) * M.base (z i) s)
      (Real.exp (12*β) * M.base (z i) s) := by
  let p (t : Spin N) := M.prob t (z i)
  have ht (t) : M.localTerm U z b i τ t ∈
      Set.Icc (Real.exp (-(6*β)) * p t) (Real.exp (6*β) * p t) := by
    have h : |β * exposure U b i τ t| ≤ 6 * β := by
      rw [abs_mul, abs_of_nonneg hb, mul_comm (6 : ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_exposure U b i τ t) hb
    exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp h).1)
      (M.prob_pos t _).le, mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp h).2)
      (M.prob_pos t _).le⟩
  have hp : Integrable p (sphereLaw N) :=
    (M.continuous_prob _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi : Integrable (M.localTerm U z b i τ) (sphereLaw N) :=
    (Continuous.uncurry_left τ (M.localTerm_continuous U z b i)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hl : Real.exp (-(6*β)) * (∫ t, p t ∂sphereLaw N) ≤ M.localZ U z b i τ := by
    rw [← integral_const_mul]
    exact integral_mono (hp.const_mul _) hi fun t => (ht t).1
  have hu : M.localZ U z b i τ ≤ Real.exp (6*β) * (∫ t, p t ∂sphereLaw N) := by
    rw [← integral_const_mul]
    exact integral_mono hi (hp.const_mul _) fun t => (ht t).2
  constructor
  · have h := div_le_div₀ (M.localTerm_pos U z b i τ s).le (ht s).1
      (M.localZ_pos U z b i τ) hu
    rw [mul_div_mul_comm, ← Real.exp_sub, show -(6*β) - 6*β = -(12*β) by ring] at h
    exact h
  · have h := div_le_div₀ (mul_nonneg (Real.exp_pos _).le (M.prob_pos s (z i)).le)
      (ht s).2 (mul_pos (Real.exp_pos _) (M.integral_prob_pos (z i))) hl
    rw [mul_div_mul_comm, ← Real.exp_sub, show 6*β - -(6*β) = 12*β by ring] at h
    exact h

theorem localValue_eq {U B : Finset Site} {i : Site} (hi : i ∈ U) (hadj : adjacent i ⊆ B)
    (z : M.Record) {b b' : Boundary N}
    (hfix : ∀ i ∈ U, ∀ j ∈ B, j ∉ U → b (i,j) = b' (i,j)) (s : Spin N) :
    M.localValue U z b i s = M.localValue U z b' i s := by
  funext τ
  have he : M.localTerm U z b i τ = M.localTerm U z b' i τ := by
    funext t
    have hx : exposure U b i τ t = exposure U b' i τ t := by
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases h : j ∈ U
      · simp only [selected, ite_eq_left h]
      · simp only [selected, ite_eq_right h, hfix i hi j (hadj hj) h]
    rw [localTerm, localTerm, hx]
  rw [localValue, localValue, localZ, localZ, he]

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
end
end
