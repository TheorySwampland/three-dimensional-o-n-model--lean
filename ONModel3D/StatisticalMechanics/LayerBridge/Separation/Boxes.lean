module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Rectangle
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Measures
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Positive product tests suffice for the two separated-row inequalities
in os/vector/bridge.md, lines 21–35 and 61. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory Prism
open scoped NNReal

theorem le_of_boxes {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure (X × X × X)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f g h : C(X,ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ h x) →
      (∫ z, f z.1 * g z.2.1 * h z.2.2 ∂μ) ≤ ∫ z, f z.1 * g z.2.1 * h z.2.2 ∂ν)
    (F : C(X × X × X,ℝ)) (hF : ∀ z, 0 ≤ F z) :
    (∫ z, F z ∂μ) ≤ ∫ z, F z ∂ν := by
  refine le_of_rectangles ?_ F hF
  intro f G hf hG
  let w (z : X × X × X) := f z.1
  have hw : Continuous w := f.continuous.comp continuous_fst
  let M (m : Measure (X × X × X)) :=
    (m.withDensity fun z => ENNReal.ofReal (w z)).map Prod.snd
  have hm (m : Measure (X × X × X)) [IsFiniteMeasure m] : IsFiniteMeasure (M m) := by
    have hi := isFiniteMeasure_withDensity_ofReal
      (hw.integrable_of_hasCompactSupport (μ := m) (.of_compactSpace _)).hasFiniteIntegral
    unfold M
    infer_instance
  have he (m : Measure (X × X × X)) (g : X × X → ℝ) (hg : Continuous g) :
      (∫ z, g z ∂M m) = ∫ z, f z.1 * g z.2 ∂m := by
    unfold M
    rw [integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun z => by
      dsimp only [w]
      rw [ENNReal.toReal_ofReal (hf z.1), smul_eq_mul])
  rw [← he μ G G.continuous, ← he ν G G.continuous]
  have := hm μ
  have := hm ν
  refine le_of_rectangles ?_ G hG
  intro g j hg hj
  have hc : Continuous (fun z : X × X => g z.1 * j z.2) :=
    (g.continuous.comp continuous_fst).mul (j.continuous.comp continuous_snd)
  rw [he μ _ hc, he ν _ hc]
  simpa only [mul_assoc] using h f g j hf hg hj

private theorem integral_scaled {X : Type*} [MeasurableSpace X] (m : Measure X)
    (r : ℝ) (F : X → ℝ) :
    (∫ z, F z ∂(Real.exp r).toNNReal • m) = Real.exp r * ∫ z, F z ∂m := by
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (Real.exp_pos r).le]

variable {N : ℕ+} {k : Fin 3} {B : Finset Site} {a b c : ℤ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)} {E : ℝ}

theorem PairUpper.of_products
    (h : ∀ f g : C(Pattern N B,ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      (∫ σ, f (rowAt k B a σ) * g (rowAt k B c σ) ∂μ.toMeasure) ≤
        Real.exp E * ((∫ x, f x ∂(rowLaw B ν).toMeasure) * ∫ x, g x ∂(rowLaw B ν).toMeasure)) :
    PairUpper k B a c μ ν E := by
  intro F hF
  let p (σ : SpinConfiguration N) := (rowAt k B a σ, rowAt k B c σ)
  have hp : Continuous p := (continuous_rowAt k B a).prodMk (continuous_rowAt k B c)
  change (∫ σ, F (p σ) ∂μ.toMeasure) ≤ _
  rw [← integral_map hp.aemeasurable F.continuous.aestronglyMeasurable, ← integral_scaled]
  refine le_of_rectangles ?_ F hF
  intro f g hf hg
  have hc : Continuous (fun z : Pattern N B × Pattern N B => f z.1 * g z.2) :=
    (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  rw [integral_map hp.aemeasurable hc.aestronglyMeasurable, integral_scaled, integral_prod_mul]
  exact h f g hf hg

theorem TripleLower.of_products
    (h : ∀ f g j : C(Pattern N B,ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ j x) →
      Real.exp (-E) * ((∫ x, f x ∂(rowLaw B ν).toMeasure) *
        (∫ x, g x ∂(rowLaw B ν).toMeasure) * (∫ x, j x ∂(rowLaw B ν).toMeasure)) ≤
        ∫ σ, f (rowAt k B a σ) * g (rowAt k B b σ) * j (rowAt k B c σ) ∂μ.toMeasure) :
    TripleLower k B a b c μ ν E := by
  intro F hF
  let p (σ : SpinConfiguration N) := (rowAt k B a σ, rowAt k B b σ, rowAt k B c σ)
  have hp : Continuous p := (continuous_rowAt k B a).prodMk
    ((continuous_rowAt k B b).prodMk (continuous_rowAt k B c))
  change _ ≤ ∫ σ, F (p σ) ∂μ.toMeasure
  rw [← integral_map hp.aemeasurable F.continuous.aestronglyMeasurable, ← integral_scaled]
  refine le_of_boxes ?_ F hF
  intro f g j hf hg hj
  have hc : Continuous (fun z : Pattern N B × Pattern N B × Pattern N B =>
      f z.1 * g z.2.1 * j z.2.2) :=
    ((f.continuous.comp continuous_fst).mul
      (g.continuous.comp continuous_snd.fst)).mul (j.continuous.comp continuous_snd.snd)
  rw [integral_map hp.aemeasurable hc.aestronglyMeasurable, integral_scaled]
  simp only [mul_assoc, integral_prod_mul f (fun z : Pattern N B × Pattern N B => g z.1 * j z.2),
    integral_prod_mul g j]
  simpa only [mul_assoc] using h f g j hf hg hj

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
