module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Test
public import Mathlib.MeasureTheory.Integral.Pi

/-! The comparison law for a chain with several groups of marks. Its times at distinct
levels are independent with density t exp(-t), and the variance of the mean reciprocal
weight tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law

open Finset MeasureTheory Filter
open Polynomial
open scoped Classical ENNReal Topology

instance probability : IsProbabilityMeasure Weight.law := by
  have h := Weight.moment 0
  simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one] at h
  have := (integrable_const_iff.mp h.1).resolve_left one_ne_zero
  have h1 := h.2
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h1
  exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h1, ENNReal.ofReal_one]⟩

/-- Independent levels of one chain. -/
def chain (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ => Weight.law

instance (k : ℕ) : IsProbabilityMeasure (chain k) := by unfold chain; infer_instance

variable {k J : ℕ} {B κ : ℝ}

theorem sample_chain (hB : 2 ≤ B) (k J : ℕ) : Sample B J (chain k) id := by
  refine ⟨fun i => measurable_pi_apply i, fun i => ?_⟩
  change Weight.Growth B J ((Measure.pi fun _ : Fin k => Weight.law).map (Function.eval i))
  rw [(measurePreserving_eval (fun _ : Fin k => Weight.law) i).map_eq]
  exact Weight.growth_law hB J

theorem chain_half (k : ℕ) : ∀ᵐ x ∂chain k, ∀ i, 0 ≤ x i :=
  (sample_chain le_rfl k 0).half

theorem level_mem (hκ : 0 < κ) : Weight.level κ ∈ Set.Icc 0 κ⁻¹ := by
  have h1 := (Weight.growth_law le_rfl 0).half
  refine ⟨integral_nonneg_of_ae (h1.mono fun x hx => inv_nonneg.mpr (by linarith)), ?_⟩
  refine (integral_mono_ae (Weight.weight_integrable hκ) (integrable_const κ⁻¹)
    (h1.mono fun t ht => inv_anti₀ hκ (le_add_of_nonneg_left ht))).trans_eq ?_
  simp

/-- Centered reciprocal. -/
def centered (κ t : ℝ) := (t + κ)⁻¹ - Weight.level κ

theorem centered_le (hκ : 0 < κ) {t : ℝ} (ht : 0 ≤ t) : |centered κ t| ≤ κ⁻¹ := by
  have h1 := level_mem hκ
  have h2 := inv_anti₀ hκ (le_add_of_nonneg_left ht)
  have h3 : 0 < (t + κ)⁻¹ := by positivity
  unfold centered
  exact abs_le.mpr ⟨by linarith [h1.2], by linarith [h1.1]⟩

theorem centered_zero (hκ : 0 < κ) : ∫ t, centered κ t ∂Weight.law = 0 := by
  unfold centered
  rw [integral_sub (Weight.weight_integrable hκ) (integrable_const _), integral_const]
  simp [Weight.level]

theorem off_diag (hκ : 0 < κ) (i j : Fin k) (hij : i ≠ j) :
    ∫ x, centered κ (x i) * centered κ (x j) ∂chain k = 0 := by
  let f (l : Fin k) (t : ℝ) := (if i = l then centered κ t else 1) * if j = l then centered κ t else 1
  have he (x : Fin k → ℝ) : centered κ (x i) * centered κ (x j) = ∏ l, f l (x l) := by
    simp only [f, prod_mul_distrib, prod_ite_eq, mem_univ, ite_true]
  simp_rw [he]
  rw [chain, integral_fintype_prod_eq_prod (E := fun _ : Fin k => ℝ) f]
  exact prod_eq_zero (mem_univ i) (by simpa [f, hij.symm] using centered_zero hκ)

theorem centered_pair (hκ : 0 < κ) (i j : Fin k) :
    Integrable (fun x => centered κ (x i) * centered κ (x j)) (chain k) ∧
      ∫ x, centered κ (x i) * centered κ (x j) ∂chain k ≤ if i = j then κ⁻¹ ^ 2 else 0 := by
  have hb : ∀ᵐ x ∂chain k, ‖centered κ (x i) * centered κ (x j)‖ ≤ κ⁻¹ ^ 2 := by
    filter_upwards [chain_half k] with x hx
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (centered_le hκ (hx i)) (centered_le hκ (hx j)) (abs_nonneg _) (by positivity)
  have hi : Integrable (fun x => centered κ (x i) * centered κ (x j)) (chain k) :=
    Integrable.of_bound (by unfold centered; fun_prop) _ hb
  refine ⟨hi, ?_⟩
  split_ifs with h
  · refine (integral_mono_ae hi (integrable_const (κ⁻¹ ^ 2))
      (hb.mono fun _ hx => (le_abs_self _).trans hx)).trans_eq ?_
    simp
  · exact (off_diag hκ _ _ h).le

theorem variance (hk : 0 < k) (hκ : 0 < κ) :
    Integrable (fun x => (weight κ x - Weight.level κ) ^ 2) (chain k) ∧
      ∫ x, (weight κ x - Weight.level κ) ^ 2 ∂chain k ≤ κ⁻¹ ^ 2 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let Y (x : Fin k → ℝ) (i j : Fin k) := centered κ (x i) * centered κ (x j)
  have h1 (x : Fin k → ℝ) : (weight κ x - Weight.level κ) ^ 2 =
      (∑ i, ∑ j, Y x i j) / (k : ℝ) ^ 2 := by
    have h2 : weight κ x - Weight.level κ = (∑ i, centered κ (x i)) / k := by
      rw [weight, avg, ← avg_const hk (Weight.level κ), avg, ← sub_div, ← sum_sub_distrib]
      rfl
    rw [h2, div_pow, sq, sum_mul]
    exact congrArg (· / (k : ℝ) ^ 2) (sum_congr rfl fun _ _ => mul_sum _ _ _)
  have hi (i j) : Integrable (fun x => Y x i j) (chain k) := (centered_pair hκ i j).1
  have hj (i) := integrable_finsetSum univ fun j _ => hi i j
  simp_rw [h1]
  refine ⟨(integrable_finsetSum univ fun i _ => hj i).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun i _ => hj i]
  have h3 (i : Fin k) : ∫ x, ∑ j, Y x i j ∂chain k ≤ κ⁻¹ ^ 2 := by
    rw [integral_finsetSum _ fun j _ => hi i j]
    exact (sum_le_sum fun j _ => (centered_pair hκ i j).2).trans_eq (by simp)
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => h3 i) (sq_nonneg _)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem variance_test (p : ℝ[X]) (hk : 0 < k) (hκ : 0 < κ) :
    Integrable (fun x => (p.eval (weight κ x) - p.eval (Weight.level κ)) ^ 2) (chain k) ∧
      ∫ x, (p.eval (weight κ x) - p.eval (Weight.level κ)) ^ 2 ∂chain k ≤
        modulus p κ⁻¹ ^ 2 * (κ⁻¹ ^ 2 / k) := by
  have h1 := variance hk hκ
  have h2 : ∀ᵐ x ∂chain k, (p.eval (weight κ x) - p.eval (Weight.level κ)) ^ 2 ≤
      modulus p κ⁻¹ ^ 2 * (weight κ x - Weight.level κ) ^ 2 := by
    filter_upwards [chain_half k] with x hx
    have ha := weight_mem hk hκ hx
    have hb := level_mem hκ
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (lipschitz p (M := κ⁻¹) (x := weight κ x) (y := Weight.level κ)
      (by positivity) (by rw [abs_of_pos ha.1]; exact ha.2) (by rw [abs_of_nonneg hb.1]; exact hb.2)) 2
    rwa [sq_abs, mul_pow, sq_abs] at h3
  have h3 := h1.1.const_mul (modulus p κ⁻¹ ^ 2)
  have hi : Integrable (fun x => (p.eval (weight κ x) - p.eval (Weight.level κ)) ^ 2) (chain k) := by
    have hm := p.continuous.measurable.comp (measurable_weight κ (sample_chain le_rfl k 0).meas)
    refine h3.mono' ((hm.sub_const _).pow_const 2).aestronglyMeasurable (h2.mono fun _ hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hi, (integral_mono_ae hi h3 h2).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h1.2 (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law
end
