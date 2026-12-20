module

public import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Consequences of an exponential moment bound for a real observable.
The sharp second-moment coefficient follows by taking the small-parameter
limit of the even part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

theorem two_add_sq_le_exp_pair (x : ℝ) :
    2 + x^2 ≤ Real.exp x + Real.exp (-x) := by
  have hn (i : ℕ) : 0 ≤ x ^ (2*i) / ((2*i).factorial : ℝ) := by
    rw [pow_mul]
    positivity
  have h := sum_le_hasSum (Finset.range 2) (fun i _ => hn i) (Real.hasSum_cosh x)
  rw [Real.cosh_eq] at h
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem second_moment_coefficient {M c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 2 + t^2 * M ≤ 2 * Real.exp (t^2 * c / 2)) : M ≤ c := by
  have ht : Tendsto (fun t : ℝ => t^2 * c / 2) (𝓝[>] 0) (𝓝 0) := by
    have hx : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((hx.pow 2).mul_const c).div_const 2
  have hl := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht).mul_const M
  rw [sub_zero,one_mul] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with t ht' hlt
  have hp : 0 < t := ht'
  have hb := (h t).trans (mul_le_mul_of_nonneg_left
    (Real.exp_bound_div_one_sub_of_interval (by positivity) hlt) zero_le_two)
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hlt)] at hb
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  linarith only [hb]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
  {G : X → ℝ} {c : ℝ}

theorem second_moment_of_exponential_bound (hG : Continuous G) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, (∫ x, Real.exp (t * G x) ∂ρ) ≤ Real.exp (t^2 * c / 2)) :
    (∫ x, G x ^ 2 ∂ρ) ≤ c := by
  apply second_moment_coefficient hc
  intro t
  have hi (s : ℝ) : Integrable (fun x => Real.exp (s * G x)) ρ :=
    (continuous_const.mul hG).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun x => G x ^ 2) ρ :=
    (hG.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (x : X) : 2 + t ^ 2 * G x ^ 2 ≤ Real.exp (t * G x) + Real.exp (-t * G x) := by
    simpa only [mul_pow,neg_mul] using two_add_sq_le_exp_pair (t * G x)
  have hb := integral_mono ((integrable_const _).add (hj.const_mul (t^2)))
    ((hi t).add (hi (-t))) he
  simp only [Pi.add_apply] at hb
  rw [integral_add (integrable_const _) (hj.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_add (hi _) (hi _)] at hb
  rw [two_mul]
  exact hb.trans (add_le_add (h t) (by simpa using h (-t)))
/-- Higher even moments are bounded by the same variance proxy, with a
constant depending only on the moment order. -/
theorem even_moment_of_exponential_bound (hG : Continuous G) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, (∫ x, Real.exp (t * G x) ∂ρ) ≤ Real.exp (t^2 * c / 2)) (n : ℕ) :
    (∫ x, G x ^ (2*n) ∂ρ) ≤ ((2*n).factorial : ℝ) * Real.exp (1/2) * c^n := by
  let K := ((2*n).factorial : ℝ)
  have hk : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun s : ℝ => K * Real.exp (1/2) * s^n) (𝓝[>] c)
      (𝓝 (K * Real.exp (1/2) * c^n)) :=
    (show Continuous fun s : ℝ => K * Real.exp (1/2) * s^n from by fun_prop).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hcs : c < s := hs
  have hpos := hc.trans_lt hcs
  let t := Real.sqrt s⁻¹
  have ht2 : t^2 = s⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hpos.le)
  have he (x : X) : (s⁻¹)^n * G x ^ (2*n) ≤ K * Real.cosh (t * G x) := by
    have hj (j : ℕ) : 0 ≤ (t * G x) ^ (2*j) / ((2*j).factorial : ℝ) := by
      rw [pow_mul]
      positivity
    have hle := le_hasSum (Real.hasSum_cosh (t * G x)) n (fun j _ => hj j)
    rw [div_le_iff₀ hk,mul_pow,pow_mul t,ht2,mul_comm _ K] at hle
    exact hle
  have hi (u : ℝ) : Integrable (fun x => Real.exp (u * G x)) ρ :=
    (continuous_const.mul hG).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun x => G x ^ (2*n)) ρ :=
    (hG.pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha : Integrable (fun x => Real.cosh (t * G x)) ρ := by
    simp only [Real.cosh_eq,← neg_mul]
    exact ((hi t).add (hi (-t))).div_const _
  have hb := integral_mono (hj.const_mul _) (ha.const_mul K) he
  rw [integral_const_mul,integral_const_mul] at hb
  have hu : (∫ x, Real.cosh (t * G x) ∂ρ) ≤ Real.exp (1/2) := by
    simp only [Real.cosh_eq,← neg_mul]
    rw [integral_div,integral_add (hi _) (hi _)]
    have hl : Real.exp (t^2 * c / 2) ≤ Real.exp (1/2) := by
      apply Real.exp_le_exp.mpr
      rw [ht2]
      exact div_le_div_of_nonneg_right (inv_mul_le_one_of_le₀ hcs.le hpos.le) (by norm_num)
    have hn := h (-t)
    rw [neg_sq] at hn
    linarith only [h t,hn,hl]
  rw [inv_pow,inv_mul_le_iff₀ (pow_pos hpos _)] at hb
  rw [mul_comm _ (s ^ n)]
  exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hk.le)
    (pow_nonneg hpos.le n))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
