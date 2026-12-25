module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Layer.Exponential
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Segment.Maximal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Convex

/-! Large conditional second moments are rare: a power of the second moment is dominated by an
exponential moment. See the end of non-gaussianity/positive/prune.md, the short segments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω I : Type} {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {U : Ω → ℝ} {α : ℝ}
  {n : ℕ}

omit mΩ in
theorem square_pow_le (hα : 0 < α) (n : ℕ) (ω : Ω) :
    (U ω ^ 2) ^ n ≤ (4 * α ^ 2 * n ^ 2) ^ n * Real.exp (|U ω| / α) := by
  have h1 := Real.pow_div_factorial_le_exp (|U ω| / α) (by positivity) (2 * n)
  have h2 : ((2 * n).factorial : ℝ) ≤ (2 * n) ^ (2 * n) := by
    exact_mod_cast Nat.factorial_le_pow (2 * n)
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
  have h3 : (U ω ^ 2) ^ n = |U ω| ^ (2 * n) := by rw [pow_mul, sq_abs]
  have h4 : (4 * α ^ 2 * (n:ℝ) ^ 2) ^ n = (2 * n) ^ (2 * n) * α ^ (2 * n) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    ring
  rw [h3, h4]
  refine h1.trans ?_
  have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (|U ω| / α)).le
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ α ^ (2 * n))
  linarith

/-- A large second moment forces a large exponential moment. -/
theorem heavy_exp {ρ : Measure Ω} [IsProbabilityMeasure ρ] (hU : Tame U) (hα : 0 < α) (hn : 1 ≤ n)
    (h : 12 * α ^ 2 * n ^ 2 ≤ ∫ ω, U ω ^ 2 ∂ρ) : 3 ^ n ≤ ∫ ω, Real.exp (|U ω| / α) ∂ρ := by
  set c := 12 * α ^ 2 * (n:ℝ) ^ 2 with hc
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 < c := by positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have t2 := tame_pow hU 2
  have h1 : c ^ (m+1) ≤ ∫ ω, (U ω ^ 2) ^ (m+1) ∂ρ := by
    have h2 := integral_mono (μ := ρ) (f := fun ω => c ^ (m+1) + (m+1) * c ^ m * (U ω ^ 2 - c))
      ((integrable_const _).add ((tame_sub_const t2 c).integrable.const_mul _))
      (tame_pow t2 (m+1)).integrable fun ω => tangent_nonneg (sq_nonneg (U ω)) hc0.le m
    refine le_trans ?_ h2
    rw [integral_add (integrable_const _) ((tame_sub_const t2 c).integrable.const_mul _),
      integral_const_mul, integral_sub t2.integrable (integrable_const c)]
    have h3 : 0 ≤ (m+1) * c ^ m * ((∫ ω, U ω ^ 2 ∂ρ) - c) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h)
    simpa using h3
  have h4 : ∫ ω, (U ω ^ 2) ^ (m+1) ∂ρ ≤
      (4 * α ^ 2 * ((m+1 : ℕ):ℝ) ^ 2) ^ (m+1) * ∫ ω, Real.exp (|U ω| / α) ∂ρ := by
    rw [← integral_const_mul]
    exact integral_mono (tame_pow t2 (m+1)).integrable
      ((tame_exp_abs hU α).integrable.const_mul _) fun ω => square_pow_le hα (m+1) ω
  have h5 : c ^ (m+1) = (4 * α ^ 2 * ((m+1 : ℕ):ℝ) ^ 2) ^ (m+1) * 3 ^ (m+1) := by
    rw [← mul_pow, hc]
    ring
  rw [h5] at h1
  exact le_of_mul_le_mul_left (h1.trans h4) (by positivity)

variable {K l : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : Ω → Measure Ω}

theorem inv_three_le (n : ℕ) : ((3:ℝ) ^ n)⁻¹ ≤ Real.exp (-n) := by
  rw [Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) ?_
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num :
    (2.7182818286:ℝ) ≤ 3)) n
  rwa [← Real.exp_natCast_mul, mul_one] at h

open scoped Classical in
/-- The conditional second moments are never large, up to a small probability. -/
theorem square_tail (hq : Regular q μ) (hU : Tame U) (hα : 0 < α) (hn : 1 ≤ n)
    (h : ∫ ω, Real.exp (|U ω| / α) ∂μ ≤ 4) : (P.mean q μ fun ξ => if ∃ l ≤ K,
      12 * α ^ 2 * n ^ 2 ≤ P.cond q μ l (fun _ ω => U ω ^ 2) ξ then 1 else 0) ≤
        4 * Real.exp (-n) := by
  have t := tame_exp_abs hU α
  have h1 := maximal_exp (P := P) hq (fun ω => (Real.exp_pos (|U ω| / α)).le)
    (t.integrable (μ := μ)) (3 ^ n)
  have h2 : (P.mean q μ fun ξ => if ∃ l ≤ K, 12 * α ^ 2 * n ^ 2 ≤
      P.cond q μ l (fun _ ω => U ω ^ 2) ξ then (1:ℝ) else 0) ≤ P.mean q μ fun ξ => if ∃ l ≤ K,
        3 ^ n ≤ P.cond q μ l (fun _ ω => Real.exp (|U ω| / α)) ξ then 1 else 0 := by
    let ξ₀ : Record K := fun _ => true
    rw [Protocol.mean, Protocol.mean, P.total_eq hq _ ξ₀, P.total_eq hq _ ξ₀]
    refine P.cond_mono hq (fun _ => integrable_const _) (fun _ => integrable_const _) fun ξ _ => ?_
    by_cases h3 : ∃ l ≤ K, 12 * α ^ 2 * n ^ 2 ≤ P.cond q μ l (fun _ ω => U ω ^ 2) ξ
    · obtain ⟨l, hl, h4⟩ := h3
      have := probability_posterior (P := P) (k := l) (ξ := ξ) hq
      rw [cond_eq_posterior hq (tame_pow hU 2).integrable] at h4
      have h5 := heavy_exp hU hα hn h4
      rw [← cond_eq_posterior hq t.integrable] at h5
      rw [ite_eq_left ⟨l, hl, by rwa [cond_eq_posterior hq (tame_pow hU 2).integrable]⟩,
        ite_eq_left ⟨l, hl, h5⟩]
    · rw [ite_eq_right h3]
      split_ifs <;> norm_num
  have h6 : (0:ℝ) < 3 ^ n := by positivity
  refine h2.trans ?_
  have h7 := h1.trans h
  rw [mul_comm, ← le_div_iff₀ h6, div_eq_mul_inv] at h7
  exact h7.trans (mul_le_mul_of_nonneg_left (inv_three_le n) (by norm_num))

open scoped Classical in
/-- The same for the second moment given the past. -/
theorem square_past (hP : Past p μ κ) (hU : Tame U) (hα : 0 < α) (hn : 1 ≤ n)
    (h : ∫ ω, Real.exp (|U ω| / α) ∂μ ≤ 4) :
    ∫ ω, (if 12 * α ^ 2 * n ^ 2 ≤ ∫ ω', U ω' ^ 2 ∂κ ω then (1:ℝ) else 0) ∂μ ≤
      4 * Real.exp (-n) := by
  have t := tame_exp_abs hU α
  have h1 := hP.pull (fun _ => 1) _ (@measurable_const _ _ _ p _) (tame_const 1) t
  simp only [one_mul] at h1
  rw [h1] at h
  have h6 : (0:ℝ) < 3 ^ n := by positivity
  have m1 : Measurable fun ω => ∫ ω', U ω' ^ 2 ∂κ ω := (hP.tame (tame_pow hU 2)).1
  have t1 : Tame fun ω => if 12 * α ^ 2 * n ^ 2 ≤ ∫ ω', U ω' ^ 2 ∂κ ω then (1:ℝ) else 0 :=
    ⟨Measurable.ite (measurableSet_le measurable_const m1) measurable_const measurable_const, 1,
      fun ω => by
        dsimp only
        split_ifs <;> simp⟩
  have h2 := integral_mono (μ := μ) t1.integrable (((hP.tame t).integrable).const_mul (3 ^ n)⁻¹)
    fun ω => by
      have := hP.prob ω
      have h3 : 0 ≤ ∫ ω', Real.exp (|U ω'| / α) ∂κ ω :=
        integral_nonneg fun ω' => (Real.exp_pos _).le
      dsimp only
      split_ifs with h4
      · rw [← div_eq_inv_mul, le_div_iff₀ h6, one_mul]
        exact heavy_exp hU hα hn h4
      · positivity
  rw [integral_const_mul] at h2
  refine h2.trans ?_
  have h8 := mul_le_mul_of_nonneg_left h (inv_pos.mpr h6).le
  have h9 := inv_three_le n
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
