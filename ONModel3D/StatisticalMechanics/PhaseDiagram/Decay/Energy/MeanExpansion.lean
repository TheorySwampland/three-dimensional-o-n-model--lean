module

public import Mathlib.Analysis.Analytic.Binomial

/-! Expansion of the inverse odd powers of the radius near a unit vector, for
the second differences at the axis in summable/laplacian.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter Asymptotics
open scoped Topology

/-- The binomial expansion of an inverse power of the radius. -/
theorem expand (k n : ℕ) {p : ℝ → ℝ} (hp : Continuous p) (h0 : p 0 = 0) :
    ∃ e : ℝ → ℝ, ContinuousAt e 0 ∧ e 0 = 0 ∧ ∀ᶠ h in 𝓝 0,
      1 / √(1 + p h)^k =
        ∑ i ∈ Finset.range (n+1), Ring.choose (-(k:ℝ)/2) i * p h^i + p h^n * e h := by
  let f (u : ℝ) : ℝ := (1+u)^(-(k:ℝ)/2)
  let S (u : ℝ) : ℝ := ∑ i ∈ Finset.range (n+1), Ring.choose (-(k:ℝ)/2) i * u^i
  let d (u : ℝ) : ℝ := (f u - S u) / u^n
  have hO : (fun u => f u - S u) =O[𝓝 0] fun u => u^(n+1) := by
    have h := (Real.one_add_rpow_hasFPowerSeriesAt_zero
      (a := -(k:ℝ)/2)).isBigO_sub_partialSum_pow (n+1)
    simp only [zero_add,FormalMultilinearSeries.partialSum,binomialSeries_apply,
      List.ofFn_const,List.prod_replicate,smul_eq_mul,← norm_pow] at h
    exact h.of_norm_right
  have hf0 : f 0 - S 0 = 0 := by
    simp [f,S,Finset.sum_range_succ']
  have hd : d =O[𝓝 0] fun u => u := by
    obtain ⟨C,hC⟩ := hO.bound
    refine .of_bound C ?_
    filter_upwards [hC] with u hu
    rcases eq_or_ne u 0 with rfl|hu0
    · simp [d,hf0]
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero n hu0)),mul_assoc,← norm_mul,
      ← pow_succ']
    exact hu
  have hd0 : d 0 = 0 := by simp [d,hf0]
  have ht : Tendsto d (𝓝 0) (𝓝 0) := hd.trans_tendsto tendsto_id
  have hq : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [h0] using hp.tendsto 0
  refine ⟨d ∘ p,?_,by simp [h0,hd0],?_⟩
  · simpa only [ContinuousAt,Function.comp_apply,h0,hd0] using ht.comp hq
  filter_upwards [hq.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with h hh
  have hb : 0 ≤ 1 + p h := by linarith
  have he : 1 / √(1 + p h)^k = f (p h) := by
    simp only [f]
    rw [neg_div,Real.rpow_neg hb,Real.rpow_div_two_eq_sqrt _ hb,Real.rpow_natCast,one_div]
  rw [he]
  change f (p h) = S (p h) + p h^n * d (p h)
  rcases eq_or_ne (p h) 0 with hz|hz
  · rw [hz,hd0,mul_zero,add_zero]
    exact sub_eq_zero.mp hf0
  · simp only [d]
    rw [mul_div_cancel₀ _ (pow_ne_zero n hz)]
    ring

theorem choose_succ (a : ℝ) (i : ℕ) :
    Ring.choose a (i+1) = Ring.choose a i * (a - i) / (i+1) := by
  rw [Ring.choose_eq_smul,Ring.choose_eq_smul,descPochhammer_succ_right,Polynomial.smeval_mul,
    Polynomial.smeval_sub,Polynomial.smeval_X,Polynomial.smeval_natCast,Nat.factorial_succ]
  simp only [pow_one,pow_zero,nsmul_eq_mul,mul_one,smul_eq_mul,Nat.cast_mul,Nat.cast_succ]
  have h₁ : (i:ℝ) + 1 ≠ 0 := by positivity
  have h₂ : ((i.factorial:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

theorem expand_five {p : ℝ → ℝ} (hp : Continuous p) (h0 : p 0 = 0) :
    ∃ e : ℝ → ℝ, ContinuousAt e 0 ∧ e 0 = 0 ∧ ∀ᶠ h in 𝓝 0,
      1 / √(1 + p h)^5 = 1 - 5/2 * p h + 35/8 * p h^2 - 105/16 * p h^3 +
        1155/128 * p h^4 + p h^4 * e h := by
  obtain ⟨e,he,he0,h⟩ := expand 5 4 hp h0
  refine ⟨e,he,he0,h.mono fun h hh => ?_⟩
  rw [hh]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,choose_succ,Ring.choose_zero_right]
  push_cast
  ring

theorem expand_nine {p : ℝ → ℝ} (hp : Continuous p) (h0 : p 0 = 0) :
    ∃ e : ℝ → ℝ, ContinuousAt e 0 ∧ e 0 = 0 ∧ ∀ᶠ h in 𝓝 0,
      1 / √(1 + p h)^9 = 1 - 9/2 * p h + 99/8 * p h^2 + p h^2 * e h := by
  obtain ⟨e,he,he0,h⟩ := expand 9 2 hp h0
  refine ⟨e,he,he0,h.mono fun h hh => ?_⟩
  rw [hh]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,choose_succ,Ring.choose_zero_right]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
