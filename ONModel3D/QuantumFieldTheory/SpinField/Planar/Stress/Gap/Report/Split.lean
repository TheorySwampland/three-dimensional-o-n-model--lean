module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Decoupling the sign and the exterior weight at one report

We apply the same total variation comparison twice. In the product
law the nonnegative exterior weight dominates its product with every
exterior test of modulus at most one. This avoids division by the
conditional mean of the exterior weight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {Ω E U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Y]
    {μ ν : Measure Ω} {A B : ℝ}

open scoped ProbabilityTheory

variable {f : U → ℝ} {g H : V → ℝ}

theorem Test.paired (hf : Test f A) (hg : Test g B) :
    Test (fun z : U × V => f z.1 * g z.2) (A * B) :=
  (hf.comp measurable_fst).mul (hg.comp measurable_snd)

theorem Test.contract (hg : Test g B) (hH : Test H 1) :
    Test (fun v => g v * H v) B := by
  simpa only [mul_one] using hg.mul hH

theorem Test.averaged {k : Ω → ℝ} (hk : Test k A) (κ : Kernel Y Ω)
    [IsMarkovKernel κ] : Test (fun y => ∫ x, k x ∂κ y) A :=
  ⟨hk.1.stronglyMeasurable.integral_kernel.measurable, fun y => hk.mean (κ y)⟩

private theorem product_bound (μ : Measure U) (ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : U → ℝ) (hg : Test g B) (hpos : ∀ v, 0 ≤ g v) (hH : Test H 1) :
    |∫ z, f z.1 * (g z.2 * H z.2) ∂μ.prod ν| ≤
      |∫ z, f z.1 * g z.2 ∂μ.prod ν| := by
  rw [integral_prod_mul f (fun v => g v * H v), integral_prod_mul f g, abs_mul, abs_mul (∫ x, f x ∂μ)]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (le_trans ?_ (le_abs_self _))) (abs_nonneg _)
  refine integral_mono ((hg.contract hH).integrable ν).abs (hg.integrable ν) fun v => ?_
  rw [abs_mul, abs_of_nonneg (hpos v)]
  exact mul_le_of_le_one_right (hpos v) (hH.2 v)

theorem split (P : Measure (U × V)) (μ : Measure U) (ν : Measure V)
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : Test f A) (hg : Test g B) (hpos : ∀ v, 0 ≤ g v) (hH : Test H 1) :
    |∫ z, f z.1 * (g z.2 * H z.2) ∂P| ≤
      |∫ z, f z.1 * g z.2 ∂P| + 2 * (A * B) * tvDist P (μ.prod ν) := by
  have h₁ := (hf.paired (hg.contract hH)).variation (μ := P) (ν := μ.prod ν)
  have h₂ := (hf.paired hg).variation (μ := P) (ν := μ.prod ν)
  have h₃ := product_bound μ ν f hg hpos hH
  have ht {x y d : ℝ} (h : |x - y| ≤ d) : |x| ≤ |y| + d :=
    by linarith only [(abs_sub_abs_le_abs_sub x y).trans h]
  have h₄ := ht h₁
  rw [abs_sub_comm] at h₂
  linarith only [h₄, h₃, ht h₂]

theorem disintegrate [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure μ]
    {x : Ω → E} {z : Ω → Y} (hx : Measurable x) (hz : Measurable z)
    {k : E → ℝ} {w : Y → ℝ} (hk : Test k A) (hw : Test w B) :
    (∫ a, k (x a) * w (z a) ∂μ) =
      ∫ y, (∫ b, k b ∂condDistrib x z μ y) * w y ∂μ.map z := by
  have hF : Test (fun p : Y × E => k p.2 * w p.1) (A * B) :=
    (hk.comp measurable_snd).mul (hw.comp measurable_fst)
  have hi := hF.integrable ((μ.map z) ⊗ₘ condDistrib x z μ)
  have he := Measure.integral_compProd hi
  rw [compProd_map_condDistrib hz.aemeasurable hx.aemeasurable,
    integral_map (hz.prodMk hx).aemeasurable hF.1.aestronglyMeasurable] at he
  simpa only [integral_mul_const] using! he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
