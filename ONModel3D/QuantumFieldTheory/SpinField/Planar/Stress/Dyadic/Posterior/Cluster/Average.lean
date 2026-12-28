module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Scale
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! Comparison on a common sample space, allowing arbitrary couplings of two noisy tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory

namespace Cluster

open Mesh.Grid

variable {Ω Ω' U I J : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace U]
    [Fintype I] [Fintype J] {ν : ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω'}
    {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}
    {T : J × Fin 2 → Ω' → ℝ} {W : J → Axis → Fin 2 → Ω' → ℝ}
    {n : ℕ} {c B D : ℝ}

def meanCost (c B : ℝ) : ℝ := cost c B * Real.sqrt (2 * scaleCost c B)

theorem meanCost_pos (hc : 0 < c) (hB : 1 ≤ B) : 0 < meanCost c B :=
  mul_pos (cost_pos hc hB) (Real.sqrt_pos.mpr (mul_pos zero_lt_two (scaleCost_pos hc hB)))

theorem average (hc : 0 < c) (hB : 1 ≤ B) {ρ : Measure U} {F X H : U → ℝ}
    (hf : Square ρ F (2 * scaleCost c B * D ^ 8))
    (hm : Measurable H) (hi : Integrable H ρ) (hn : ∀ u, 0 ≤ H u)
    (hp : ∀ᵐ u ∂ρ, |X u| ≤ cost c B * F u * Real.sqrt (H u)) :
    (∫ u, |X u| ∂ρ) ≤ meanCost c B * D ^ 4 * Real.sqrt (∫ u, H u ∂ρ) := by
  have hg : Integrable (fun u => Real.sqrt (H u) ^ 2) ρ := by
    simpa only [Real.sq_sqrt (hn _)] using hi
  have hu : Integrable (fun u => F u * Real.sqrt (H u)) ρ :=
    ((memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr hf.integrable).integrable_mul
      ((memLp_two_iff_integrable_sq hm.sqrt.aestronglyMeasurable).mpr hg)
  have hv := OrderedPhase.Wick.abs_integral_mul_le_sqrt hf.integrable hg
  simp only [Real.sq_sqrt (hn _)] at hv
  have ht := cost_pos hc hB
  have hs := scaleCost_pos hc hB
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hu.const_mul (cost c B))
    (hp.mono fun _ hu => hu.trans_eq (mul_assoc _ _ _))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hv) ht.le).trans ?_
  have hh := Real.sqrt_le_sqrt hf.le
  rw [show D ^ 8 = (D ^ 4) ^ 2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)] at hh
  dsimp only [meanCost]
  rw [mul_assoc (cost c B), mul_assoc (cost c B)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)) ht.le

theorem gap_test (ν : ProbabilityMeasure Ω) (μ : ProbabilityMeasure Ω')
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ k a j, Measurable (W k a j))
    {y : U → I × Fin 2 → ℝ} {z : U → J × Fin 2 → ℝ} (hy : Measurable y) (hz : Measurable z)
    (i : Fin n → I) (j : Fin n → J) (b b' : Fin n → Axis) :
    Gap.Report.Test (fun u => tvDist (joint ν S V (y u) i b) (joint μ T W (z u) j b')) 2 := by
  let κ : Kernel U (Data n) := ⟨fun u => joint ν S V (y u) i b,
    (measurable_joint ν hS hV i b).comp hy⟩
  let η : Kernel U (Data n) := ⟨fun u => joint μ T W (z u) j b',
    (measurable_joint μ hT hW j b').comp hz⟩
  have hk : IsMarkovKernel κ := ⟨fun _ => joint_probability ν hS hV _ i b⟩
  have hl : IsMarkovKernel η := ⟨fun _ => joint_probability μ hT hW _ j b'⟩
  exact Gap.Report.variation_test κ η

theorem mean_gap (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ k a j, Controlled ν c B (V k a j))
    (hT : ∀ u, Controlled μ c B (T u)) (hW : ∀ k a j, Controlled μ c B (W k a j))
    {ρ : ProbabilityMeasure U} {q : U → Ω × (I × Fin 2 → ℝ)} {q' : U → Ω' × (J × Fin 2 → ℝ)}
    (hq : MeasurePreserving q ρ.toMeasure (ν.toMeasure.prod (noise I)))
    (hq' : MeasurePreserving q' ρ.toMeasure (μ.toMeasure.prod (noise J)))
    (i : Fin n → I) (j : Fin n → J) (b b' : Fin n → Axis)
    (he : ∀ᵐ u ∂ρ.toMeasure, ∀ k a, output S (q u) (i k,a) = output T (q' u) (j k,a)) :
    (∫ u, |mixed ν S V (output S (q u)) n i b - mixed μ T W (output T (q' u)) n j b'|
      ∂ρ.toMeasure) ≤ meanCost c B * (dimension I + dimension J) ^ 4 *
      Real.sqrt (∫ u, tvDist (joint ν S V (output S (q u)) i b)
        (joint μ T W (output T (q' u)) j b') ∂ρ.toMeasure) := by
  have hs := fun u => (hS u).measurable
  have hv := fun k a t => (hV k a t).measurable
  have ht := fun u => (hT u).measurable
  have hw := fun k a t => (hW k a t).measurable
  have hg := gap_test ν μ hs hv ht hw ((measurable_output hs).comp hq.measurable)
    ((measurable_output ht).comp hq'.measurable) i j b b'
  have h := ((scale_square hc hB hS).comap hq).max_pair ((scale_square hc hB hT).comap hq')
  refine average hc hB (h.mono ?_) hg.1 (hg.integrable ρ.toMeasure)
    (fun _ => tvDist_nonneg) ?_
  · have h₁ := dimension_pos I
    have h₂ := dimension_pos J
    have h₃ := scaleCost_pos hc hB
    rw [two_mul, add_mul]
    gcongr
    · exact le_add_of_nonneg_right h₂.le
    · exact le_add_of_nonneg_left h₁.le
  filter_upwards [he] with u hu
  have hy := size_pos (output S (q u))
  have hz := size_pos (output T (q' u))
  rcases le_total (size (output S (q u))) (size (output T (q' u))) with hle | hle
  · rw [max_eq_right (pow_le_pow_left₀ hy.le hle 3)]
    exact mixed_gap hc hB hS hV hT hW hle le_rfl b b' hu
  · rw [max_eq_left (pow_le_pow_left₀ hz.le hle 3)]
    exact mixed_gap hc hB hS hV hT hW le_rfl hle b b' hu

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
