module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Sampling
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The centered lattice field is a single continuous strong-dual valued
function of the configuration. This also gives all finite-scale moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace

variable {N : ℕ+}

/-- A common finite cutoff controls the tail on any bounded family of tests,
independently of all spins. -/
theorem uniform_tail (v : SpinSpace N) (R : Scale) (U : Set (Field N)) (hU : U ∈ 𝓝 0) :
    ∃ s : Finset Site, ∀ t, Disjoint t s →
      ∀ σ, ∑ x ∈ t, atom v R σ x ∈ U := by
  obtain ⟨⟨B,ε⟩, ⟨hB,hε⟩, hsub⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis Metric.nhds_basis_ball).mem_iff.mp hU
  obtain ⟨C,_,hC⟩ :=
    (PolynormableSpace.withSeminorms ℝ (SpinTest N)).isVonNBounded_iff_seminorm_bounded.mp
      hB ⟨sampleSeminorm N, continuous_sampleSeminorm N⟩
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp ((summable_atomWeight v R).mul_right C) ε hε
  refine ⟨s, fun t ht σ => hsub ?_⟩
  intro f hf
  rw [Metric.mem_ball, dist_zero_right, sum_apply]
  calc
    ‖∑ x ∈ t, atom v R σ x f‖ ≤ ∑ x ∈ t, atomWeight v R x * C :=
      norm_sum_le_of_le _ fun x _ => (norm_atom_le v R σ x f).trans
        (mul_le_mul_of_nonneg_left (hC f hf).le (atomWeight_nonneg v R x))
    _ ≤ ‖∑ x ∈ t, atomWeight v R x * C‖ := Real.le_norm_self _
    _ < ε := hs t ht

/-- The sum is in the strong dual, before selecting any particular test. -/
def fluctuation (v : SpinSpace N) (R : Scale) (σ : SpinConfiguration N) : Field N :=
  ∑' x, atom v R σ x

theorem hasSum_atom (v : SpinSpace N) (R : Scale) (σ : SpinConfiguration N) :
    HasSum (atom v R σ) (fluctuation v R σ) := by
  apply Summable.hasSum
  refine summable_iff_vanishing.mpr fun U hU => ?_
  obtain ⟨s,hs⟩ := uniform_tail v R U hU
  exact ⟨s,fun t ht => hs t ht σ⟩

theorem tendstoUniformly_atom (v : SpinSpace N) (R : Scale) :
    TendstoUniformly (fun t σ => ∑ x ∈ t, atom v R σ x) (fluctuation v R) atTop := by
  intro u hu
  rw [uniformity_eq_comap_nhds_zero_swapped, mem_comap] at hu
  obtain ⟨U,hU,hsub⟩ := hu
  obtain ⟨V,hV,hclosed,hVU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨s,hs⟩ := uniform_tail v R V hV
  filter_upwards [eventually_ge_atTop s] with t ht
  intro σ
  apply hsub
  apply hVU
  change fluctuation v R σ - ∑ x ∈ t, atom v R σ x ∈ V
  apply hclosed.mem_of_tendsto ((hasSum_atom v R σ).sub_const (∑ x ∈ t, atom v R σ x))
  filter_upwards [eventually_ge_atTop t] with r hr
  change (∑ x ∈ r, atom v R σ x) - ∑ x ∈ t, atom v R σ x ∈ V
  rw [← Finset.sum_sdiff (f := atom v R σ) hr, add_sub_cancel_right]
  exact hs (r \ t) (Finset.sdiff_disjoint.mono_right ht) σ

theorem continuous_fluctuation (v : SpinSpace N) (R : Scale) :
    Continuous (fluctuation v R) :=
  (tendstoUniformly_atom v R).continuous
    (Frequently.of_forall fun t => continuous_finsetSum t fun x _ => continuous_atom v R x)

/-- Existence for every dimension, centering vector and positive real scale,
with pointwise evaluation for every configuration, including null sets. -/
theorem isFluctuation (v : SpinSpace N) (R : Scale) :
    IsFluctuation v R (fluctuation v R) := by
  refine ⟨(continuous_fluctuation v R).measurable, fun σ f => ?_⟩
  have he : HasSum (fun x => atom v R σ x f) (fluctuation v R σ f) :=
    (hasSum_atom v R σ).mapL (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) f)
  simp only [atom_apply] at he
  exact he

theorem fluctuation_unique {v : SpinSpace N} {R : Scale} {F : SpinConfiguration N → Field N}
    (hF : IsFluctuation v R F) : F = fluctuation v R := by
  funext σ
  ext f
  exact (hF.2 σ f).unique ((isFluctuation v R).2 σ f)

theorem exists_unique_fluctuation (v : SpinSpace N) (R : Scale) :
    ∃! F : SpinConfiguration N → Field N, IsFluctuation v R F :=
  ⟨fluctuation v R, isFluctuation v R, fun _ h => fluctuation_unique h⟩

theorem continuous_product {n : ℕ} (f : Fin n → SpinTest N) :
    Continuous fun ω : Field N => ∏ i, ω (f i) :=
  continuous_finsetProd _ fun i _ => continuous_eval_const (f i)

/-- All mixed moments at a finite scale exist for every spin law, with no Gibbs
or ergodicity hypothesis. -/
theorem integrable_fluctuation_product (ν : ProbabilityMeasure (SpinConfiguration N))
    (v : SpinSpace N) (R : Scale) {n : ℕ} (f : Fin n → SpinTest N) :
    Integrable (fun ω : Field N => ∏ i, ω (f i)) (ν.map (fluctuation v R)).toMeasure := by
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure
    (continuous_product f).aestronglyMeasurable (continuous_fluctuation v R).measurable.aemeasurable]
  exact ((continuous_product f).comp (continuous_fluctuation v R)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem mixedMoment_fluctuation (ν : ProbabilityMeasure (SpinConfiguration N))
    (v : SpinSpace N) (R : Scale) {n : ℕ} (f : Fin n → SpinTest N) :
    mixedMoment (ν.map (fluctuation v R)) f = ∫ σ, ∏ i, fluctuation v R σ (f i) ∂ν.toMeasure :=
  integral_map (continuous_fluctuation v R).measurable.aemeasurable
    (continuous_product f).aestronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
