module

public import ONModel3D.StatisticalMechanics.Directional.Selection
public import ONModel3D.StatisticalMechanics.Specification
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing a common mixture identity to the limiting conditional law,
ising-ii/random.md, lines 32 and 112–114. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {X : Type} [MeasurableSpace X] {N : ℕ+}

theorem mix_limit (P : Measure X) [IsProbabilityMeasure P]
    (μ : ProbabilityMeasure (SpinConfiguration N))
    (K : Kernel X (SpinConfiguration N)) [IsMarkovKernel K]
    (f : ℕ → X → ProbabilityMeasure (SpinConfiguration N)) (hf : ∀ n, Measurable (f n))
    (hl : ∀ᵐ x ∂P, ∃ q : ProbabilityMeasure (SpinConfiguration N),
      Tendsto (fun n => f n x) atTop (𝓝 q) ∧ K x = q.toMeasure)
    (he : ∀ (n : ℕ) (F : C(SpinConfiguration N,ℝ)),
      (∫ x, ∫ σ, F σ ∂(f n x).toMeasure ∂P) = ∫ σ, F σ ∂μ.toMeasure) :
    K ∘ₘ P = μ.toMeasure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let A (n : ℕ) (x : X) := ∫ σ, F σ ∂(f n x).toMeasure
  have hm (n : ℕ) : AEStronglyMeasurable (A n) P := by
    let κ : Kernel X (SpinConfiguration N) :=
      ⟨fun x => (f n x).toMeasure, measurable_subtypeVal.comp (hf n)⟩
    exact (F.continuous.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂P, ‖A n x‖ ≤ ‖F‖ := by
    refine ae_of_all _ fun x => ?_
    simpa only [A, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := (f n x).toMeasure) (ae_of_all _ F.norm_coe_le_norm)
  have hlim : ∀ᵐ x ∂P, Tendsto (fun n => A n x) atTop (𝓝 (∫ σ, F σ ∂K x)) := by
    filter_upwards [hl] with x hx
    obtain ⟨q,hq,hK⟩ := hx
    rw [hK]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq F
  have ht := tendsto_integral_of_dominated_convergence (fun _ => ‖F‖) hm
    (integrable_const _) hb hlim
  have hi : Integrable F (K ∘ₘ P) :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  refine (Kernel.integral_comp hi).trans (tendsto_nhds_unique ht ?_)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n F.toContinuousMap).symm)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
