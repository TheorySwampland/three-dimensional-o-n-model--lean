module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Product

/-! # Restricting a finite sum of product readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

variable {ι : Type} [Fintype ι]

def assemble (a : ℝ) (f g : ι → Ω → ℝ) (q : Ω × Ω) :=
  a * ∑ i, f i q.1 * g i q.2

variable [IsProbabilityMeasure μ]
    {f g u v : ι → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem integrable_assemble (a : ℝ)
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, Integrable (g i) μ) :
    Integrable (assemble a f g) (μ.prod μ) :=
  (integrable_finsetSum Finset.univ fun i _ => (hf i).mul_prod (hg i)).const_mul _

theorem Row.sum (ha : mA ≤ m) (hb : mB ≤ m)
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, Integrable (g i) μ)
    (hu : ∀ i, Row μ mA (f i) (u i)) (hv : ∀ i, Row μ mB (g i) (v i)) (a : ℝ) :
    Row (μ.prod μ) (mA.prod mB) (assemble a f g) (assemble a u v) := by
  have h (i) := (hu i).prod (hv i) ha hb (hf i) (hg i)
  refine ⟨measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => (h i).measurable),
    integrable_assemble _ (fun i => (hu i).integrable) (fun i => (hv i).integrable),?_⟩
  intro S hs
  unfold assemble
  rw [integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun i _ => ((hu i).integrable.mul_prod (hv i).integrable).integrableOn),
    integral_finsetSum _ (fun i _ => ((hf i).mul_prod (hg i)).integrableOn)]
  exact congrArg (a * ·) (Finset.sum_congr rfl fun i _ => (h i).on_set _ hs)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
