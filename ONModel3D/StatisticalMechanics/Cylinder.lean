module

public import QFTModel.ONModel3D.Definition
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Constructions.Projective

/-! Continuous cylinder tests determine the law and its weak topology. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {S : Finset Site} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Restrict a configuration to the support of a continuous test. -/
def observe (F : C(Pattern N S, ℝ)) : C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => F (fun i => σ i.val), F.continuous.comp (continuous_pi fun i => continuous_apply i.val)⟩

/-- Every fixed finite region eventually lies inside the centered cube. -/
theorem eventually_subset_box (S : Finset Site) : ∀ᶠ r in atTop, S ⊆ box r := by
  change ∀ᶠ r : ℕ in atTop, ∀ x ∈ S, x ∈ box r
  apply (eventually_all_finset S).mpr
  intro x _
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_ge_atTop (x i).natAbs] with r hr
  omega

/-- Equality of all continuous finite-dimensional tests determines the full law. -/
theorem ext_of_observe (h : ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
    ∫ σ, observe F σ ∂μ.toMeasure = ∫ σ, observe F σ ∂ν.toMeasure) : μ = ν := by
  apply Subtype.ext
  let P (I : Finset Site) := ν.toMeasure.map (I.restrict (π := fun _ => Spin N))
  have hν : IsProjectiveLimit (α := fun _ : Site => Spin N) ν.toMeasure P := fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hν
  intro I
  have hm : Measurable (I.restrict (π := fun _ => Spin N)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  unfold P
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure
    (μ := μ.toMeasure.map (I.restrict (π := fun _ => Spin N)))
    (ν := ν.toMeasure.map (I.restrict (π := fun _ => Spin N))) ?_
  intro F
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  exact h I F.toContinuousMap

/-- For probability laws on the compact spin product, local convergence is weak convergence.
This works along arbitrary filters. -/
theorem tendsto_iff_observe {ι : Type*} {l : Filter ι}
    {u : ι → ProbabilityMeasure (SpinConfiguration N)} :
    Tendsto u l (𝓝 ν) ↔ ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
      Tendsto (fun i => ∫ σ, observe F σ ∂(u i).toMeasure) l
        (𝓝 (∫ σ, observe F σ ∂ν.toMeasure)) := by
  constructor
  · intro hu S F
    exact ((ProbabilityMeasure.continuous_integral_continuousMap
      (observe F)).tendsto _).comp hu
  intro hu
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ρ hρ
  apply ext_of_observe
  intro S F
  have hc := hρ.continuousAt_comp
    (ProbabilityMeasure.continuous_integral_continuousMap (observe F)).continuousAt
  exact eq_of_nhds_neBot (hc.clusterPt.mono (hu S F))

/-- There can be at most one local limit of the whole sequence, at any temperature. -/
theorem free_unique (hμ : IsFreeBoundaryState β μ) (hν : IsFreeBoundaryState β ν) : μ = ν :=
  ext_of_observe fun S F => tendsto_nhds_unique (hμ S F) (hν S F)

instance (N : ℕ+) : Subsingleton (CriticalState N) :=
  ⟨fun μ ν => Subtype.ext (free_unique μ.property ν.property)⟩

end QFTModel.ONModel3D.StatisticalMechanics
end
