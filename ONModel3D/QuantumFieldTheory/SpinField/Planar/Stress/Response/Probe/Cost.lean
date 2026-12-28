module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.MeanAbs

/-! Absolute expectation bounds for finite linear combinations of
tested score differences. The estimates retain their tuple-dependent
prices when summed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G : Ω → ℝ} {A B : ℝ}

namespace MeanAbs

theorem nonneg (hf : MeanAbs μ F A) : 0 ≤ A :=
  (integral_nonneg fun _ => abs_nonneg _).trans hf.bound

theorem estimate (hf : MeanAbs μ F A) : |∫ p, F p ∂μ| ≤ A :=
  abs_integral_le_integral_abs.trans hf.bound

theorem mono (hf : MeanAbs μ F A) (h : A ≤ B) : MeanAbs μ F B :=
  ⟨hf.integrable, hf.bound.trans h⟩

theorem congr (hf : MeanAbs μ F A) (h : ∀ p, F p = G p) : MeanAbs μ G A :=
  funext h ▸ hf

theorem sum_price {ι : Type} {s : Finset ι} {f : Ω → ι → ℝ} {b : ι → ℝ}
    (hf : ∀ i ∈ s, MeanAbs μ (fun p => f p i) (b i)) :
    MeanAbs μ (fun p => ∑ i ∈ s, f p i) (∑ i ∈ s, b i) := by
  have hi : Integrable (fun p => ∑ i ∈ s, f p i) μ :=
    integrable_finsetSum s fun i hi => (hf i hi).integrable
  have hj : Integrable (fun p => ∑ i ∈ s, |f p i|) μ :=
    integrable_finsetSum s fun i hi => (hf i hi).integrable.abs
  refine ⟨hi, (integral_mono hi.abs hj (fun p => Finset.abs_sum_le_sum_abs _ _)).trans ?_⟩
  rw [integral_finsetSum s fun i hi => (hf i hi).integrable.abs]
  exact Finset.sum_le_sum fun i hi => (hf i hi).bound

end MeanAbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
