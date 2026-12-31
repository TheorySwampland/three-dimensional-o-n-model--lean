module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Product

/-! Sum the unnormalised report fibres. Both boundary observations
and the mismatch factor remain on the original probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {Y : Ω → ι} {Z : Ω → U × V}
    {f : U → ℝ} {g : V → ℝ} {κ : ℝ}

def part (μ : Measure Ω) (Y : Ω → ι) (Z : Ω → U × V) (i : ι) :=
  (μ.restrict (Y ⁻¹' {i})).map Z

def loss (μ : Measure Ω) (Y : Ω → ι) (Z : Ω → U × V) (ω : Ω) :=
  let p := part μ Y Z (Y ω)
  fraction p (separate p) (Z ω)

theorem evaluate_test (hy : Measurable Y) (hz : Measurable Z)
    {G : ι → U × V → ℝ} (h : ∀ i, UnitTest (G i)) :
    UnitTest (fun ω => G (Y ω) (Z ω)) := by
  have hm : Measurable (Function.uncurry G) :=
    measurable_from_prod_countable_right fun i => (h i).measurable
  exact ⟨hm.comp (hy.prodMk hz),fun ω => (h (Y ω)).nonneg (Z ω),
    fun ω => (h (Y ω)).upper (Z ω)⟩

theorem loss_test (hy : Measurable Y) (hz : Measurable Z) : UnitTest (loss μ Y Z) :=
  evaluate_test hy hz (G := fun i => fraction (part μ Y Z i) (separate (part μ Y Z i)))
    (fun _ => fraction_test _ _)

theorem decompose (μ : Measure Ω) (hy : Measurable Y)
    {F : Ω → ℝ} (hf : Integrable F μ) :
    (∫ ω, F ω ∂μ) = ∑ i, ∫ ω in Y ⁻¹' {i}, F ω ∂μ := by
  have hd (i : ι) := hy (measurableSet_singleton i)
  have he (ω) : F ω = ∑ i, (Y ⁻¹' {i}).indicator F ω := by
    rw [sum_eq_single_of_mem (Y ω) (mem_univ _)]
    · exact (Set.indicator_of_mem (show ω ∈ Y ⁻¹' {Y ω} from rfl) F).symm
    exact fun i _ hi => Set.indicator_of_notMem (show ω ∉ Y ⁻¹' {i} from Ne.symm hi) F
  calc
    _ = ∫ ω, ∑ i, (Y ⁻¹' {i}).indicator F ω ∂μ := integral_congr_ae (.of_forall he)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hf.indicator (hd i))]
      exact sum_congr rfl fun i _ => integral_indicator (hd i)

variable [IsFiniteMeasure μ]

instance (i : ι) : IsFiniteMeasure (part μ Y Z i) := by unfold part; infer_instance

omit [Fintype ι] in
theorem single_report (hz : Measurable Z) (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y)
    (h₁ : Integrable (fun ω => f (Z ω).1) μ)
    (h₂ : Integrable (fun ω => g (Z ω).2) μ)
    (h₃ : Integrable (fun ω => f (Z ω).1 * g (Z ω).2) μ)
    (hy : Measurable Y) (hk : 0 < κ) (i : ι) (hl : κ ≤ (part μ Y Z i).real Set.univ) :
    (∫ ω in Y ⁻¹' {i}, f (Z ω).1*g (Z ω).2 ∂μ) ≤
      κ⁻¹ * (∫ ω, f (Z ω).1 ∂μ) * (∫ ω in Y ⁻¹' {i}, g (Z ω).2 ∂μ) +
        ∫ ω in Y ⁻¹' {i}, loss μ Y Z ω * (f (Z ω).1*g (Z ω).2) ∂μ := by
  let p := part μ Y Z i
  let D := Y ⁻¹' {i}
  have h₄ {u : U × V → ℝ} (hm : Measurable u) (hi : Integrable (fun ω => u (Z ω)) μ) :
      Integrable u p :=
    (integrable_map_measure hm.aestronglyMeasurable hz.aemeasurable).mpr hi.restrict
  have h₅ {u : U × V → ℝ} (hm : Measurable u) :
      (∫ z, u z ∂p) = ∫ ω in D, u (Z ω) ∂μ :=
    integral_map hz.aemeasurable hm.aestronglyMeasurable
  have hm : Measurable (fun z : U × V => f z.1) := hf.comp measurable_fst
  have hn : Measurable (fun z : U × V => g z.2) := hg.comp measurable_snd
  have hb := fibre hf hg hf₀ hg₀ (h₄ hm h₁) (h₄ hn h₂) (h₄ (hm.mul hn) h₃) hk hl
  have hu : Measurable (fun z : U × V => f z.1 * g z.2) := hm.mul hn
  have hv : Measurable (fun z => fraction p (separate p) z * (f z.1 * g z.2)) :=
    (fraction_test p (separate p)).measurable.mul hu
  rw [h₅ hu,h₅ hm,h₅ hn,h₅ hv] at hb
  refine hb.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hk.le)) (integral_nonneg fun _ => hg₀ _)) ?_)
  · exact setIntegral_le_integral h₁ (.of_forall fun _ => hf₀ _)
  · refine le_of_eq (setIntegral_congr_fun (hy (measurableSet_singleton i)) fun ω hw => ?_)
    have he : Y ω = i := hw
    simp only [loss,he,p]

theorem report (hz : Measurable Z) (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y)
    (h₁ : Integrable (fun ω => f (Z ω).1) μ)
    (h₂ : Integrable (fun ω => g (Z ω).2) μ)
    (h₃ : Integrable (fun ω => f (Z ω).1 * g (Z ω).2) μ)
    (hy : Measurable Y) (hk : 0 < κ) (hl : ∀ i, κ ≤ (part μ Y Z i).real Set.univ) :
    (∫ ω, f (Z ω).1*g (Z ω).2 ∂μ) ≤
      κ⁻¹ * (∫ ω, f (Z ω).1 ∂μ) * (∫ ω, g (Z ω).2 ∂μ) +
        ∫ ω, loss μ Y Z ω * (f (Z ω).1*g (Z ω).2) ∂μ := by
  have hi : Integrable (fun ω => loss μ Y Z ω * (f (Z ω).1*g (Z ω).2)) μ :=
    (loss_test hy hz).integrable_mul h₃
  rw [decompose μ hy h₃,decompose μ hy h₂,decompose μ hy hi,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => single_report hz hf hg hf₀ hg₀ h₁ h₂ h₃ hy hk i (hl i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
