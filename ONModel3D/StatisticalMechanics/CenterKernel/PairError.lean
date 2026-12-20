module

public import ONModel3D.StatisticalMechanics.CenterKernel.Error
public import ONModel3D.StatisticalMechanics.CenterKernel.PairCost
import Mathlib.Algebra.BigOperators.Intervals

/-! The sum of the prediction errors under any coupling of strip
marginals, center-kernel/rigid.md, lines 85–90, and latent.md, line 63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison

open MeasureTheory

variable {N : ℕ+}

def errors (c : Comparison N) (a b : ℕ) (σ τ : SpinConfiguration N) : ℝ :=
  ∑ j ∈ Finset.Ico a b, (c.loss j σ + c.loss j τ)

theorem errors_nonneg (c : Comparison N) (a b : ℕ) (σ τ : SpinConfiguration N) :
    0 ≤ c.errors a b σ τ :=
  Finset.sum_nonneg fun j _ => add_nonneg (c.loss_nonneg j σ) (c.loss_nonneg j τ)

theorem errors_integral (c : Comparison N) (hβ : 0 ≤ c.β) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b+1 ≤ c.L)
    {π : ProbabilityMeasure (Pattern N (c.band a b) × Pattern N (c.band a b))}
    (hπ : Plan (c.band a b) c.left c.right π) :
    let F := fun z : Pattern N (c.band a b) × Pattern N (c.band a b) =>
      c.errors a b (fillRegion (c.band a b) c.ω z.1) (fillRegion (c.band a b) c.ω z.2)
    Integrable F π.toMeasure ∧ (∫ z, F z ∂π.toMeasure) ≤ 2 := by
  let f (j : ℕ) (z : Pattern N (c.band a b) × Pattern N (c.band a b)) :=
    c.loss j (fillRegion (c.band a b) c.ω z.1) + c.loss j (fillRegion (c.band a b) c.ω z.2)
  have hi (j : ℕ) (hj : j ∈ Finset.Ico a b) : Integrable (f j) π.toMeasure := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
    exact integrable_pair π c.ω (c.loss_measurable hβ (ha.trans hl) (by omega))
      (c.loss_bound hβ (ha.trans hl) (by omega))
  refine ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans_le ?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.Ico a b, (c.value (j+1) - c.value j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
      have hj' := ha.trans hl
      have hL : j+1 ≤ c.L := by omega
      exact (hπ.integral_add c.ω (c.loss_measurable hβ hj' hL)
        (c.loss_in_band hj' hL hl hu) (c.loss_bound hβ hj' hL)).trans_le
        (c.loss_le hβ hj' (by omega))
    _ = c.value b - c.value a := Finset.sum_Ico_sub c.value hab
    _ ≤ 2 := (sub_le_self _ (c.value_nonneg a)).trans (c.value_le hβ (ha.trans hab) hb)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison
end
