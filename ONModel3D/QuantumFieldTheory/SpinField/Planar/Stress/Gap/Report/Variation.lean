module

public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Total variation used in the noisy annulus report

The average in the matching hypothesis is a Bochner integral. Its
integrand is measurable by the joint kernel Radon–Nikodym formula.
We also record the test bound for the full variation convention.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {Ω E U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Y]
    {μ ν : Measure Ω} {A B : ℝ}

/-- A measurable test with a specified pointwise bound. -/
def Test (f : Ω → ℝ) (A : ℝ) : Prop := Measurable f ∧ ∀ x, |f x| ≤ A

variable {f : Ω → ℝ}

theorem Test.integrable (hf : Test f A) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable A
    (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hf.2 x))

theorem Test.mean (hf : Test f A) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    |∫ x, f x ∂μ| ≤ A := by
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using!
    norm_integral_le_of_norm_le_const (μ := μ) (f := f)
      (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hf.2 x))

theorem Test.mul {g : Ω → ℝ} (hf : Test f A) (hg : Test g B) :
    Test (fun x => f x * g x) (A * B) := by
  refine ⟨hf.1.mul hg.1, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hf.2 x) (hg.2 x) (abs_nonneg _) ((abs_nonneg _).trans (hf.2 x))

theorem Test.comp {g : E → Ω} (hf : Test f A) (hg : Measurable g) : Test (f ∘ g) A :=
  ⟨hf.1.comp hg, fun _ => hf.2 _⟩

theorem Test.neg (hf : Test f A) : Test (fun x => -f x) A :=
  ⟨hf.1.neg, fun x => (abs_neg _).trans_le (hf.2 x)⟩

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem estimate_mono (hf : Test f A) (h : μ ≤ ν) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ A * (ν.real Set.univ - μ.real Set.univ) := by
  have hn (x) : 0 ≤ A + f x := by linarith only [(abs_le.mp (hf.2 x)).1]
  have he := integral_mono_measure h (Eventually.of_forall hn)
    ((integrable_const A).add (hf.integrable ν))
  rw [integral_add (integrable_const A) (hf.integrable μ),
    integral_add (integrable_const A) (hf.integrable ν), integral_const, integral_const,
    smul_eq_mul, smul_eq_mul] at he
  linarith only [he]

private theorem estimate_one (hf : Test f A) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ A * tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hl := estimate_mono hf hs.le_on
  have hr := estimate_mono hf.neg hs.ge_on_compl
  simp only [integral_neg, measureReal_restrict_apply_univ] at hr hl
  rw [hs.tvDist_eq, ← integral_add_compl hs.measurableSet (hf.integrable μ),
    ← integral_add_compl hs.measurableSet (hf.integrable ν)]
  linarith only [hl, hr]

theorem Test.variation (hf : Test f A) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ A * tvDist μ ν := by
  have hn := estimate_one (μ := μ) (ν := ν) hf.neg
  simp only [integral_neg] at hn
  exact abs_le.mpr ⟨by linarith only [hn], estimate_one hf⟩

theorem measurable_variation (κ η : Kernel Y Ω) [IsFiniteKernel κ] [IsFiniteKernel η]
    [MeasurableSpace.CountableOrCountablyGenerated Y Ω] :
    Measurable (fun y => tvDist (κ y) (η y)) := by
  have hq : Measurable (fun z : Y × Ω => |1 - (κ.rnDeriv η z.1 z.2).toReal|) :=
    continuous_abs.measurable.comp (measurable_const.sub (κ.measurable_rnDeriv η).ennreal_toReal)
  have hi := (hq.stronglyMeasurable.integral_kernel_prod_right' (κ := η)).measurable
  have hs := ((κ.singularPart η).measurable_coe MeasurableSet.univ).ennreal_toReal
  suffices he : ∀ y, tvDist (κ y) (η y) =
      (∫ x, |1 - (κ.rnDeriv η y x).toReal| ∂η y) +
        (((κ.singularPart η) y) Set.univ).toReal by
    simp_rw [he]
    exact hi.add hs
  intro y
  rw [tvDist_eq_integral_abs_rnDeriv_add_singularPart,
    Kernel.singularPart_eq_singularPart_measure]
  refine congrArg (· + _) (integral_congr_ae ?_)
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := y)] with x hx
  rw [hx]

theorem variation_test (κ η : Kernel Y Ω) [IsMarkovKernel κ] [IsMarkovKernel η]
    [MeasurableSpace.CountableOrCountablyGenerated Y Ω] :
    Test (fun y => tvDist (κ y) (η y)) 2 := by
  refine ⟨measurable_variation κ η, fun y => ?_⟩
  rw [abs_of_nonneg tvDist_nonneg]
  simpa only [probReal_univ, one_add_one_eq_two] using tvDist_le_add (μ := κ y) (ν := η y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
