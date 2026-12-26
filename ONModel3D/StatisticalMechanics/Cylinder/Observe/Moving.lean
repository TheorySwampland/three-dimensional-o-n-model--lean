module

public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Guard
import Mathlib.Tactic

/-! Moving bounded tests under weighted weak convergence of finite nonnegative measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {V : Type} [MeasurableSpace V] {ν : Measure V} {Y : V → E} {b : V → ℝ} {B : ℝ}

theorem dist_le_cap (hB : 0 ≤ B) (hY : Measurable Y) (hb : Integrable b ν)
    (hp : ∀ z, 0 ≤ b z) {f F : E →ᵇ ℝ} {k : ℕ} (hf : ∀ x, ‖f x - F x‖ ≤ cap hB k x) :
    dist (∫ z, f (Y z) * b z ∂ν) (∫ z, F (Y z) * b z ∂ν) ≤
      ∫ z, cap hB k (Y z) * b z ∂ν := by
  rw [dist_eq_norm, ← integral_sub (Hellinger.test_int f hY hb) (Hellinger.test_int F hY hb)]
  refine norm_integral_le_of_norm_le (Hellinger.test_int _ hY hb) (ae_of_all _ fun z => ?_)
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hp z)]
  exact mul_le_mul_of_nonneg_right (hf _) (hp _)

variable [ProperSpace E] {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → E} {a : ∀ n, Ω n → ℝ} {q : ℝ}

theorem moving (hZ : ∀ n, Measurable (Z n))
    (ha : ∀ᶠ n in atTop, Integrable (a n) (μ n) ∧ ∀ z, 0 ≤ a n z)
    (hY : Measurable Y) (hb : Integrable b ν)
    (h : ∀ F : E →ᵇ ℝ, Tendsto (fun n => ∫ z, F (Z n z) * a n z ∂μ n) atTop
      (𝓝 (q * ∫ z, F (Y z) * b z ∂ν)))
    {f : ℕ → E →ᵇ ℝ} {F : E →ᵇ ℝ} (hB : 0 ≤ B)
    (hbd : ∀ n z, ‖f n z - F z‖ ≤ B)
    (hc : ∀ z, Tendsto (fun p : ℕ × E => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z))) :
    Tendsto (fun n => ∫ z, f n (Z n z) * a n z ∂μ n) atTop
      (𝓝 (q * ∫ z, F (Y z) * b z ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := (integral_cap hB hY hb).const_mul q
  rw [mul_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [ha, eventually_cap hB hbd hc k, (h (cap hB k)).eventually (gt_mem_nhds hk),
    Metric.tendsto_nhds.mp (h F) (ε / 2) (half_pos hε)] with n hn h₁ h₂ h₃
  refine lt_of_le_of_lt (dist_triangle _ (∫ z, F (Z n z) * a n z ∂μ n) _) ?_
  simpa only [add_halves] using
    add_lt_add ((dist_le_cap hB (hZ n) hn.1 hn.2 h₁).trans_lt h₂) h₃

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe
end
