module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Shift
public import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Tactic

/-! Coordinatewise domination of a finite product, including infinite
radial reference measures. Marginal integration avoids a normalization
of the coordinates outside the changed set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

open Function (update)

variable {I Ω : Type} [MeasurableSpace Ω] {μ : I → Measure Ω} [∀ i, SigmaFinite (μ i)]
  {g : I → Ω → Ω} {c : I → ℝ≥0∞}

private theorem lmarginal_le [DecidableEq I] (hg : ∀ i, Measurable (g i))
    (hc : ∀ i, c i ≠ ⊤) (h : ∀ i, (μ i).map (g i) ≤ c i • μ i)
    {f : (I → Ω) → ℝ≥0∞} (hf : Measurable f) (S : Finset I) (x : I → Ω) :
    lmarginal μ S (fun y => f fun i => g i (y i)) x ≤
      (∏ i ∈ S, c i) * lmarginal μ S f (fun i => g i (x i)) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i S hi ih =>
    have hm : Measurable fun y : I → Ω => f fun j => g j (y j) :=
      hf.comp (measurable_pi_iff.mpr fun j => (hg j).comp (measurable_pi_apply j))
    let F (z : Ω) := lmarginal μ S f (update (fun j => g j (x j)) i z)
    have hF : Measurable F := (hf.lmarginal μ).comp (measurable_update _)
    have hu (z : Ω) : (fun j => g j (update x i z j)) = update (fun j => g j (x j)) i (g i z) := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      simp [hj]
    have hgF : (∫⁻ z, F (g i z) ∂μ i) ≤ c i * ∫⁻ z, F z ∂μ i := by
      rw [← lintegral_map hF (hg i)]
      exact (lintegral_mono' (h i) (le_refl F)).trans_eq (lintegral_smul_measure _ _)
    rw [lmarginal_insert _ hm hi, lmarginal_insert f hf hi, prod_insert hi,
      mul_comm (c i), mul_assoc]
    refine le_trans ?_ (mul_le_mul_right hgF _)
    rw [← lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun j _ => hc j)]
    refine lintegral_mono fun z => ?_
    simpa only [hu, F] using ih (update x i z)

/-- Multiply the coordinate bounds. Only the original measures need to
be sigma-finite. -/
theorem map_pi_le [Fintype I] [Nonempty Ω] (hg : ∀ i, Measurable (g i))
    (hc : ∀ i, c i ≠ ⊤) (h : ∀ i, (μ i).map (g i) ≤ c i • μ i) :
    (Measure.pi μ).map (fun x i => g i (x i)) ≤ (∏ i, c i) • Measure.pi μ := by
  classical
  obtain ⟨z⟩ := ‹Nonempty Ω›
  have hm : Measurable fun x : I → Ω => fun i => g i (x i) :=
    measurable_pi_iff.mpr fun i => (hg i).comp (measurable_pi_apply i)
  refine Measure.le_iff.mpr fun A hA => ?_
  have hf : Measurable (A.indicator (1 : (I → Ω) → ℝ≥0∞)) := measurable_one.indicator hA
  rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map (measurable_one.indicator hA) hm]
  simpa only [lmarginal_univ] using lmarginal_le hg hc h hf univ (fun _ => z)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
