module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PosteriorLimit
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith

/-! The final conditional second-moment bound of longitudinal-zero/sparse.md,
line 87, using a uniform fourth moment. The conditional estimate is used
only at indices where the record weights are probability kernels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory Filter
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω]

theorem second_tail_le_fourth {μ : Measure Ω} {B : Ω → ℝ}
    (hi : Integrable (fun x => B x ^ 4) μ) {M : ℝ} (hM : 0 < M) :
    (∫ x, if M < |B x| then B x ^ 2 else 0 ∂μ) ≤ (∫ x, B x ^ 4 ∂μ) / M^2 := by
  rw [← integral_div]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hi.div_const _)
    (ae_of_all _ fun x => ?_)
  · change 0 ≤ if M < |B x| then B x^2 else 0
    split
    · exact sq_nonneg _
    · exact le_rfl
  · change (if M < |B x| then B x^2 else 0) ≤ B x^4 / M^2
    split
    · rename_i hx
      have hs := pow_le_pow_left₀ hM.le hx.le 2
      rw [sq_abs] at hs
      rw [le_div_iff₀ (sq_pos_of_pos hM), show (4 : ℕ) = 2 + 2 by rfl, pow_add]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    · positivity

variable (μ : ProbabilityMeasure Ω) {l : Filter ι} {B : ι → Ω → ℝ}
    {I : ι → Type*} [∀ i, Fintype (I i)] {p : ∀ i, Ω → I i → ℝ}
    (hB : ∀ i, Measurable (B i))
    (hB₂ : ∀ i, Integrable (fun x => B i x ^ 2) μ.toMeasure)
    (hB₄ : ∃ C : ℝ, ∀ᶠ i in l, Integrable (fun x => B i x ^ 4) μ.toMeasure ∧
      (∫ x, B i x ^ 4 ∂μ.toMeasure) ≤ C)
    (hp : ∀ᶠ i in l, ∀ k, Measurable (fun x => p i x k))
    (hn : ∀ᶠ i in l, ∀ x k, 0 ≤ p i x k)
    (hs : ∀ᶠ i in l, ∀ x, ∑ k, p i x k = 1)
    (htest : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ h : I i → ℝ, (∀ k, |h k| ≤ 1) →
      |∫ x, B i x * (∑ k, p i x k * h k) ∂μ.toMeasure| < ε)

include hB hB₂ hB₄ hp hn hs htest

theorem tendsto_estimate_sq_of_fourth :
    Tendsto (fun i => ∑ k, mass μ.toMeasure (p i) k *
      estimate μ.toMeasure (p i) (B i) k ^ 2) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hB₄
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have htail : Tendsto (fun M : ℝ => C / M^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  obtain ⟨M, hM, hcut⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  filter_upwards [hp, hn, hs, hC, htest (ε/4 / M) (by positivity)] with i hpi hni hsi hi ht
  have hsmall := (second_tail_le_fourth hi.1 hM).trans_lt
    ((div_le_div_of_nonneg_right hi.2 (sq_nonneg M)).trans_lt hcut)
  obtain ⟨g, hg, he⟩ := exists_sum_abs_score μ.toMeasure hpi hni hsi (hB i) (hB₂ i)
  have hscore : M * (∑ k, |score μ.toMeasure (p i) (B i) k|) < ε/4 := by
    rw [mul_comm, he, ← lt_div_iff₀ hM]
    exact lt_of_le_of_lt (le_abs_self _) (ht g hg)
  have hm (k) : 0 ≤ mass μ.toMeasure (p i) k := integral_nonneg fun x => hni x k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (Finset.sum_nonneg fun k _ => mul_nonneg (hm k) (sq_nonneg _))]
  refine (sum_mass_mul_estimate_sq_le_tail μ.toMeasure hpi hni hsi
    (hB i) (hB₂ i) hM).trans_lt ?_
  linarith only [hscore, hsmall]

theorem eventually_estimate_sq_le_of_fourth (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, (∑ k, mass μ.toMeasure (p i) k *
      estimate μ.toMeasure (p i) (B i) k ^ 2) ≤ ε :=
  (tendsto_estimate_sq_of_fourth μ hB hB₂ hB₄ hp hn hs htest).eventually
    (ge_mem_nhds hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
