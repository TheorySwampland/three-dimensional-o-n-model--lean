module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Moment
import Mathlib.Tactic.Positivity

/-! Inward conditioning consumes each ratio against the product of
earlier ones. Recover the original product by one interpolation
against the joint bound for the private reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X H : ι → Ω → ℝ} {a κ : ℝ}

def Inward (μ : Measure Ω) (X : ι → Ω → ℝ) (level : ι → ℕ) : Prop :=
  ∀ i (s : Finset ι), i ∉ s → (∀ j ∈ s, level j ≤ level i) →
    value μ (X i * ∏ j ∈ s, X j) ≤ value μ (∏ j ∈ s, X j)

theorem Inward.moment {level : ι → ℕ} (h : Inward μ X level) : Moment μ X 1 := by
  intro s
  rw [one_pow]
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [value]
    obtain ⟨i,hi,hm⟩ := exists_max_image s level hs
    have h₁ := h i (s.erase i) (notMem_erase _ _) fun j hj => hm j (mem_of_mem_erase hj)
    rw [← mul_prod_erase s X hi]
    exact h₁.trans (ih _ (erase_ssubset hi))

def ratio (X H : ι → Ω → ℝ) (i : ι) (ω : Ω) := X i ω / H i ω

theorem ratio_integrable (hx : ∀ i, UnitTest (X i)) (hh : ∀ i, UnitTest (H i))
    (hk : 0 < κ) (hl : ∀ i ω, κ ≤ H i ω) (s : Finset ι) :
    Integrable (∏ i ∈ s, ratio X H i) μ := by
  have hm : Measurable (∏ i ∈ s, ratio X H i) := by
    rw [show (∏ i ∈ s, ratio X H i) = (fun ω => ∏ i ∈ s, ratio X H i ω)
      from funext (fun _ => Finset.prod_apply ..)]
    exact Finset.measurable_prod _ fun i _ => (hx i).measurable.div (hh i).measurable
  refine (integrable_const ((1/κ)^s.card)).mono' hm.aestronglyMeasurable (.of_forall fun ω => ?_)
  have hn (i : ι) : 0 ≤ ratio X H i ω := div_nonneg ((hx i).nonneg ω) ((hh i).nonneg ω)
  rw [Finset.prod_apply,Real.norm_of_nonneg (prod_nonneg fun i _ => hn i),← prod_const]
  exact prod_le_prod₀ (fun i _ => hn i) fun i _ =>
    div_le_div₀ zero_le_one ((hx i).upper ω) hk (hl i ω)

theorem recover (hx : ∀ i, UnitTest (X i)) (hh : ∀ i, UnitTest (H i))
    (hk : 0 < κ) (hl : ∀ i ω, κ ≤ H i ω) (ha : 0 < a) {level : ι → ℕ}
    (hr : Inward μ (ratio X H) level) (hH : Moment μ H (a^2)) : Moment μ X a := by
  intro s
  have hu := UnitTest.prod hx s
  have hv := UnitTest.prod hh s
  have hn (ω) : 0 ≤ (∏ i ∈ s, ratio X H i) ω := by
    rw [Finset.prod_apply]
    exact prod_nonneg fun i _ => div_nonneg ((hx i).nonneg ω) ((hh i).nonneg ω)
  rw [← one_mul (a^s.card)]
  refine interpolate zero_lt_one (pow_pos ha _)
    (ratio_integrable hx hh hk hl s) hv.integrable hu.integrable hn hv.nonneg ?_ ?_ ?_
  · intro ω
    refine (hu.square ω).trans_eq ?_
    rw [Finset.prod_apply,Finset.prod_apply,Finset.prod_apply,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (div_mul_cancel₀ _ (hk.trans_le (hl i ω)).ne').symm
  · simpa only [one_pow] using hr.moment s
  · rw [← pow_mul,mul_comm,pow_mul]
    exact hH s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
