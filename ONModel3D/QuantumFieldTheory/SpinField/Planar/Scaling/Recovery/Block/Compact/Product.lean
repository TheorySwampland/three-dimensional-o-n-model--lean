module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Row

/-! # A product of projected coefficients on the product probability space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

variable [IsProbabilityMeasure μ] {f g u v : Ω → ℝ}

def tensor (f g : Ω → ℝ) (q : Ω × Ω) := f q.1 * g q.2

theorem Row.left (hu : Row μ mA f u) (ha : mA ≤ m)
    (hf : Integrable f μ) (hg : Integrable g μ)
    {S : Set (Ω × Ω)} (hs : MeasurableSet S)
    (hc : ∀ y, MeasurableSet[mA] {x | (x,y) ∈ S}) :
    (∫ q in S, tensor u g q ∂μ.prod μ) = ∫ q in S, tensor f g q ∂μ.prod μ := by
  have he (a : Ω → ℝ) (y : Ω) :
      (∫ x, S.indicator (tensor a g) (x,y) ∂μ) =
        (∫ x in {x | (x,y) ∈ S}, a x ∂μ) * g y := by
    rw [← integral_indicator (ha _ (hc y)),← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x => by
      by_cases h : (x,y) ∈ S <;> simp [Set.indicator,tensor,h])
  rw [← integral_indicator hs,← integral_indicator hs,
    integral_prod_symm (S.indicator (tensor u g)) ((hu.integrable.mul_prod hg).indicator hs),
    integral_prod_symm (S.indicator (tensor f g)) ((hf.mul_prod hg).indicator hs)]
  exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [he,he,hu.on_set _ (hc y)])

theorem Row.right (hv : Row μ mB g v) (hb : mB ≤ m)
    (hf : Integrable f μ) (hg : Integrable g μ)
    {S : Set (Ω × Ω)} (hs : MeasurableSet S)
    (hc : ∀ x, MeasurableSet[mB] {y | (x,y) ∈ S}) :
    (∫ q in S, tensor f v q ∂μ.prod μ) = ∫ q in S, tensor f g q ∂μ.prod μ := by
  have he (b : Ω → ℝ) (x : Ω) :
      (∫ y, S.indicator (tensor f b) (x,y) ∂μ) =
        f x * ∫ y in {y | (x,y) ∈ S}, b y ∂μ := by
    rw [← integral_indicator (hb _ (hc x)),← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by
      by_cases h : (x,y) ∈ S <;> simp [Set.indicator,tensor,h])
  rw [← integral_indicator hs,← integral_indicator hs,
    integral_prod (S.indicator (tensor f v)) ((hf.mul_prod hv.integrable).indicator hs),
    integral_prod (S.indicator (tensor f g)) ((hf.mul_prod hg).indicator hs)]
  exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [he,he,hv.on_set _ (hc x)])

theorem Row.prod (hu : Row μ mA f u) (hv : Row μ mB g v) (ha : mA ≤ m) (hb : mB ≤ m)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Row (μ.prod μ) (mA.prod mB) (tensor f g) (tensor u v) := by
  refine ⟨(hu.measurable.comp measurable_fst).mul (hv.measurable.comp measurable_snd),
    hu.integrable.mul_prod hv.integrable,?_⟩
  intro S hs
  have hm := MeasurableSpace.prod_mono ha hb _ hs
  exact (hu.left ha hf hv.integrable hm (fun _ => measurable_prodMk_right hs)).trans
    (hv.right hb hf hg hm (fun _ => measurable_prodMk_left hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
