module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Order.Lattice

/-! Integral bounds from pointwise comparisons that hold eventually at
almost every frequency. The comparison functions need no measurability
because dominated convergence is applied to the minimum with the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u l : ℕ → X → ℝ}
  {g f : X → ℝ} {c : ℝ}

theorem integral_le_of_eventually_le_tendsto
    (hu : ∀ n, Integrable (u n) μ) (hg : Integrable g μ) (hf : Integrable f μ)
    (hb : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖u n x‖ ≤ g x)
    (hc : Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 c))
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => l n x) atTop (𝓝 (f x)))
    (hle : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, l n x ≤ u n x) :
    (∫ x, f x ∂μ) ≤ c := by
  have hi (n) : Integrable (fun x => min (u n x) (f x)) μ := (hu n).inf hf
  have ht : Tendsto (fun n => ∫ x, min (u n x) (f x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => g x + ‖f x‖)
      (.of_forall fun n => (hi n).aestronglyMeasurable) ?_ (hg.add hf.norm) ?_
    · filter_upwards [hb] with n hn
      filter_upwards [hn] with x hx
      exact (norm_inf_le_add (u n x) (f x)).trans (add_le_add hx le_rfl)
    · filter_upwards [hl,hle] with x hx he
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hx.min_left tendsto_const_nhds
        (he.mono fun _ hn => min_le_min hn le_rfl) (.of_forall fun _ => min_le_right _ _)
  exact le_of_tendsto_of_tendsto' ht hc fun n =>
    integral_mono (hi n) (hu n) fun _ => min_le_left _ _

theorem le_integral_of_eventually_le_tendsto
    (hu : ∀ n, Integrable (u n) μ) (hg : Integrable g μ) (hf : Integrable f μ)
    (hb : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖u n x‖ ≤ g x)
    (hc : Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 c))
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => l n x) atTop (𝓝 (f x)))
    (hle : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, u n x ≤ l n x) :
    c ≤ ∫ x, f x ∂μ := by
  rw [← neg_le_neg_iff,← integral_neg]
  refine integral_le_of_eventually_le_tendsto (u := fun n x => -u n x)
    (l := fun n x => -l n x) (fun n => (hu n).neg) hg hf.neg ?_ ?_ ?_ ?_
  · simpa only [norm_neg] using hb
  · simpa only [integral_neg] using hc.neg
  · exact hl.mono fun _ hx => hx.neg
  · exact hle.mono fun _ hx => hx.mono fun _ hn => neg_le_neg hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
