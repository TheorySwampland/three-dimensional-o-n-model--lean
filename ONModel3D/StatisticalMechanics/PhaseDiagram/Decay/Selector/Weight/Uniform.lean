module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight.Result
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! One polynomial approximates `1 / (t + κ)` for all measures of the same growth, lemma five
of decay-vanish.md, section five. The polynomial is `(1 - q t / q (-κ)) / (t + κ)` with `q` close
to `cos (ξ √t)` on the half line and large at `-κ`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight

open Finset MeasureTheory Polynomial Filter

/-- Lemma five: the same polynomial serves all powers up to `r`. -/
theorem exists_weight {κ B ε : ℝ} (hκ : 0 < κ) (hB : 0 < B) (hε : 0 < ε) (r : ℕ) :
    ∃ (P : ℝ[X]) (J : ℕ), ∀ m : Measure ℝ, Growth B J m → ∀ s, 1 ≤ s → s ≤ r →
      Integrable (fun t => |P.eval t - (t + κ)⁻¹| ^ s) m ∧
        ∫ t, |P.eval t - (t + κ)⁻¹| ^ s ∂m ≤ ε := by
  let c : ℝ := (6 * (r + 1) * (B + 1))⁻¹
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc : 0 < c := by positivity
  have hcs (s : ℕ) (hs : s ≤ r) : 18 * c ^ 2 * s ^ 2 * B ≤ 1 := by
    have h1 : (s : ℝ) ^ 2 ≤ (r + 1) ^ 2 := by
      have : (s : ℝ) ≤ r := by exact_mod_cast hs
      gcongr
      linarith
    have h2 : c ^ 2 * (36 * (r + 1) ^ 2 * (B + 1) ^ 2) = 1 := by
      simp only [c]
      field_simp
      norm_num
    calc 18 * c ^ 2 * s ^ 2 * B ≤ 18 * c ^ 2 * (r + 1) ^ 2 * (B + 1) ^ 2 := by
          have : B ≤ (B + 1) ^ 2 := by nlinarith
          gcongr
      _ ≤ c ^ 2 * (36 * (r + 1) ^ 2 * (B + 1) ^ 2) := by
          have : 0 ≤ c ^ 2 * (r + 1) ^ 2 * (B + 1) ^ 2 := by positivity
          linarith
      _ = 1 := h2
  -- the size at the negative point
  set x : ℝ := min 1 (ε / (B * (1 + 2 ^ r))) with hx
  have hx0 : 0 < x := lt_min one_pos (by positivity)
  have hcosh : Tendsto (fun ξ : ℝ => Real.cosh (ξ * √κ)) atTop atTop :=
    tendsto_atTop_mono (fun ξ => by
      rw [Real.cosh_eq]
      simp only [Function.comp, id]
      linarith [Real.exp_pos (-(ξ * √κ))])
      ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const
        (Real.sqrt_pos.mpr hκ))).atTop_div_const two_pos)
  obtain ⟨ξ, hξ⟩ := (hcosh.eventually (eventually_ge_atTop (1 + 2 / (κ * x)))).exists
  obtain ⟨q, J, h1, h2⟩ := exists_cos hc ξ hκ.le one_pos
  have hq : 2 / (κ * x) ≤ q.eval (-κ) := by have := (abs_le.mp h2).1; linarith
  have hq0 : 0 < q.eval (-κ) := lt_of_lt_of_le (by positivity) hq
  -- the quotient
  have hdvd : (X + C κ : ℝ[X]) ∣ 1 - C (q.eval (-κ))⁻¹ * q := by
    have h3 : (X + C κ : ℝ[X]) = X - C (-κ) := by rw [C_neg, sub_neg_eq_add]
    rw [h3, dvd_iff_isRoot, IsRoot, eval_sub, eval_one, eval_mul, eval_C, inv_mul_cancel₀ hq0.ne',
      sub_self]
  obtain ⟨P, hP⟩ := hdvd
  refine ⟨P, J * r, fun m hm s hs hsr => ?_⟩
  have hpoint : ∀ᵐ t ∂m, |P.eval t - (t + κ)⁻¹| ^ s ≤ x ^ s * (1 + series c J √t ^ s) := by
    filter_upwards [hm.half] with t ht
    have ht0 : 0 < t + κ := by linarith
    have h3 : (t + κ) * P.eval t = 1 - (q.eval (-κ))⁻¹ * q.eval t := by
      have := congrArg (eval t) hP
      simpa [mul_comm] using this.symm
    have h4 : P.eval t - (t + κ)⁻¹ = -((q.eval (-κ))⁻¹ * q.eval t) / (t + κ) := by
      rw [eq_div_iff ht0.ne', sub_mul, inv_mul_cancel₀ ht0.ne']
      linear_combination h3
    have h5 : |q.eval t| ≤ 1 + series c J √t := by
      have h6 := abs_le.mp (h1 t ht)
      have h7 := abs_le.mp (Real.abs_cos_le_one (ξ * √t))
      rw [one_mul] at h6
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hS := series_nonneg c J √t
    have h8 : |P.eval t - (t + κ)⁻¹| ≤ x / 2 * (1 + series c J √t) := by
      rw [h4, abs_div, abs_neg, abs_mul, abs_of_pos ht0, abs_of_pos (inv_pos.mpr hq0),
        div_le_iff₀ ht0]
      have h9 : (q.eval (-κ))⁻¹ ≤ κ * x / 2 := by
        rw [inv_le_comm₀ hq0 (by positivity), inv_div]
        exact hq
      calc _ ≤ κ * x / 2 * (1 + series c J √t) := mul_le_mul h9 h5 (abs_nonneg _) (by positivity)
        _ = x / 2 * (1 + series c J √t) * κ := by ring
        _ ≤ x / 2 * (1 + series c J √t) * (t + κ) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h10 := add_pow_le zero_le_one hS s
    rw [one_pow] at h10
    calc _ ≤ (x / 2 * (1 + series c J √t)) ^ s := pow_le_pow_left₀ (abs_nonneg _) h8 s
      _ = (x / 2) ^ s * (1 + series c J √t) ^ s := mul_pow _ _ _
      _ ≤ (x / 2) ^ s * (2 ^ (s - 1) * (1 + series c J √t ^ s)) := by gcongr
      _ ≤ (x / 2) ^ s * (2 ^ s * (1 + series c J √t ^ s)) := by
          gcongr
          · norm_num
          · omega
      _ = _ := by rw [div_pow]; field_simp
  obtain ⟨hi, hI⟩ := integral_series hB (J := J) hs (hcs s hsr)
    (hm.mono (Nat.mul_le_mul_left J hsr))
  have h0 : Integrable (fun _ : ℝ => (1 : ℝ)) m := by simpa using hm.integrable 0 (Nat.zero_le _)
  have hu : ∫ _t : ℝ, (1 : ℝ) ∂m ≤ B := by simpa using hm.bound 0 (Nat.zero_le _)
  have hd : Integrable (fun t => x ^ s * (1 + series c J √t ^ s)) m := (h0.add hi).const_mul _
  have hf : Integrable (fun t => |P.eval t - (t + κ)⁻¹| ^ s) m := by
    refine hd.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (hpoint.mono fun t ht => ?_)
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hf, (integral_mono_ae hf hd hpoint).trans ?_⟩
  rw [integral_const_mul, integral_add h0 hi]
  have h3 : x ^ s ≤ x := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
    rw [pow_succ]
    exact mul_le_of_le_one_left hx0.le (pow_le_one₀ hx0.le (min_le_left _ _))
  have h4 : (2 : ℝ) ^ s ≤ 2 ^ r := pow_le_pow_right₀ one_le_two hsr
  calc _ ≤ x * (B + 2 ^ r * B) := by
        refine mul_le_mul h3 (add_le_add hu (hI.trans (by gcongr))) (add_nonneg
          (integral_nonneg fun _ => zero_le_one)
          (integral_nonneg fun t => pow_nonneg (series_nonneg _ _ _) _)) hx0.le
    _ ≤ ε / (B * (1 + 2 ^ r)) * (B + 2 ^ r * B) := by
        refine mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = ε := by field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight
end
