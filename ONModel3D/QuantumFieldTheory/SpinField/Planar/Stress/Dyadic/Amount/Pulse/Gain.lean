module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.White.Noise

/-! The reference drift is the prediction using only the original pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Posterior.Precision

variable {Ω E I J K : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype I] [Fintype J] [Fintype K]

def shiftMean (μ : ProbabilityMeasure Ω) (G : I → Ω → ℝ) (X : Ω → ℝ)
    (p : Precision.Sample Ω I) :=
  Precision.mean μ G X p - ∫ x, X x ∂μ.toMeasure

def price (μ : ProbabilityMeasure Ω) (G : I → Ω → ℝ) (X : Ω → ℝ) :=
  ∫ p, shiftMean μ G X p ^ 2 ∂μ.toMeasure.prod (Heat.noise I)

def gain [StandardBorelSpace Ω] [Nonempty Ω] (μ : ProbabilityMeasure Ω) (s : Ω → E)
    (G : I → Ω → ℝ) (X : Ω → ℝ) :=
  ∫ e, price (prior (condDistrib id s μ.toMeasure) e) G X ∂μ.toMeasure.map s

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]
    {G : I → Ω → ℝ} {X : Ω → ℝ}

theorem integrable_price (ρ : Measure E) [IsFiniteMeasure ρ]
    (κ : Kernel E Ω) [IsMarkovKernel κ] (hG : ∀ i, Measurable (G i)) (hX : Continuous X) :
    Integrable (fun e => price (prior κ e) G X) ρ := by
  have hμ : Measurable fun e => (prior κ e).toMeasure := κ.measurable
  have ht := measurable_mean_family (prior κ) hμ (S := fun _ => G) (X := fun _ => X)
    (fun i => (hG i).comp measurable_snd) (hX.measurable.comp measurable_snd)

  have hx : Measurable (fun e => ∫ x, X x ∂κ e) :=
    (hX.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hm := ((ht.sub (hx.comp measurable_fst)).pow_const 2).stronglyMeasurable
  have hh := (hm.integral_kernel_prod_right'
    (κ := κ.prod (Kernel.const E (Heat.noise I)))).measurable
  simp only [Kernel.prod_apply, Kernel.const_apply] at hh
  obtain ⟨D,hd⟩ := compact_bound hX
  refine .of_bound hh.aestronglyMeasurable ((D+D)^2) (.of_forall fun e => ?_)
  rw [Real.norm_eq_abs]
  refine abs_mean _ fun p => ?_
  have hp := post_probability (prior κ e) hG (Precision.report G p)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add (abs_mean (post (prior κ e) G (Precision.report G p)) hd) (abs_mean (κ e) hd))) 2

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω] in
theorem price_nonneg (μ : ProbabilityMeasure Ω) (G : I → Ω → ℝ) (X : Ω → ℝ) :
    0 ≤ price μ G X := integral_nonneg fun _ => sq_nonneg _

variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace E] [Nonempty E]
    (μ : ProbabilityMeasure Ω) {s : Ω → E}
    {T : I × Fin 2 → Ω → ℝ} {A : J → Ω → ℝ} {B : K → Ω → ℝ}

theorem predicted (hs : Measurable s) (hT : ∀ u, Continuous (T u))
    (hA : ∀ u, Continuous (A u)) (hB : ∀ u, Continuous (B u)) :
    excess ((μ.toMeasure.prod (Heat.noise (I × Fin 2 ⊕ (J ⊕ K)))).map (triple s T A B))
        measurable_fst ≤
      ENNReal.ofReal ((∑ i, gain μ s (Sum.elim T (two A B 1 1)) (A i)) / 2) := by
  let κ := condDistrib id s μ.toMeasure
  let ρ := μ.toMeasure.map s
  let R := Sum.elim T (two A B 1 1)
  let F (e : E) := ∑ i, price (prior κ e) R (A i)
  have hr : ∀ i, Measurable (R i) :=
    measurable_elim (fun i => (hT i).measurable) (fun i => (continuous_two hA hB 1 1 i).measurable)
  have hi (i : J) := integrable_price ρ κ hr (hA i)
  have hf : Integrable F ρ := integrable_finsetSum _ fun i _ => hi i

  have he : (∑ i, gain μ s R (A i)) = ∫ e, F e ∂ρ :=
    (integral_finsetSum _ fun i _ => hi i).symm
  refine (triple_le μ hs (fun u => (hT u).measurable)
    (fun i => (continuous_scale hA 1 i).measurable)
    (fun i => (continuous_scale hB 1 i).measurable)).trans ?_
  change _ ≤ ENNReal.ofReal ((∑ i, gain μ s R (A i)) / 2)
  rw [he,← integral_div,
    ofReal_integral_eq_lintegral_ofReal (hf.div_const 2) (.of_forall fun e =>
      div_nonneg (Finset.sum_nonneg fun i _ => price_nonneg ..) zero_le_two)]
  exact lintegral_mono fun e =>
    conditioned_klDiv_le (prior κ e) hT hA hB (fun i => ∫ x, A i x ∂κ e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
