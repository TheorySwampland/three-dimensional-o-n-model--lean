module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Definition
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Tensorizing the change of measure formula for translations of a finite
array. The logarithmic density adds across independent coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology NNReal

theorem weighted_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {g f : Ω → ℝ} (hg : Measurable g)
    (hf : Integrable f (μ.withDensity fun x => ENNReal.ofReal (Real.exp (g x)))) :
    Integrable (fun x => Real.exp (g x) * f x) μ := by
  rw [integrable_withDensity_iff_integrable_smul' hg.exp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hf
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using hf

theorem change_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Ω → Ω} {g : Ω → ℝ} (hp : Measurable p) (hg : Measurable g)
    (h : μ.map p = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (g x)))) :
    Integrable (fun x => Real.exp (g x)) μ := by
  have hh := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure μ)
  rw [h] at hh
  simpa only [mul_one] using weighted_integrable (μ := μ) hg (integrable_const (1:ℝ))

theorem pi_shift {T Ω : Type} [Fintype T] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : T → Ω → Ω) (g : T → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (h : ∀ i, μ.map (f i) = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (g i x)))) :
    (Measure.pi (fun _ : T => μ)).map (fun x i => f i (x i)) =
      (Measure.pi (fun _ : T => μ)).withDensity (fun x =>
        ENNReal.ofReal (Real.exp (∑ i, g i (x i)))) := by
  have hm (i) : IsProbabilityMeasure (μ.map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  rw [Measure.pi_map_pi (f := f) (fun i => (hf i).aemeasurable)]
  refine Measure.pi_eq fun s hs => ?_
  have hi (i : T) := change_integrable (hf i) (hg i) (h i)
  let G (i : T) (x : Ω) := Real.exp (g i x)
  have hx : Integrable (fun x => ∏ i, G i (x i)) (Measure.pi fun i => μ.restrict (s i)) :=
    Integrable.fintype_prod (fun i => (hi i).restrict)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp only [Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun x =>
    Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)), integral_fintype_prod_eq_prod G,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i).restrict
    (ae_of_all _ fun _ => (Real.exp_pos _).le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation
end
