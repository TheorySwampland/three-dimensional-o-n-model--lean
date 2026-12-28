module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Riemann
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann

/-! # Cell integrals for weighted lattice readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace ContactGrid

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)

variable {n : ℕ}

/-- One index for every sampled center, with the field's own half-open cells. -/
def indices (a : Spacing) (y : Config 2 n) : Fin n → Site :=
  translationSite a.val ∘ y

theorem measurable_indices (a : Spacing) :
    Measurable (indices (n := n) a) :=
  Measurable.of_eval fun i => (measurable_translationSite a).comp (measurable_pi_apply i)

theorem indices_mass (a : Spacing) (x : Fin n → Site) :
    ((volume : Measure (Config 2 n)).map (indices a)).real {x} = a.val ^ (3 * n) := by
  have hc : (indices (n := n) a) ⁻¹' {x} = Set.univ.pi fun i => Critical.cell a (x i) := by
    ext y
    simp only [indices, Critical.cell, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_univ_pi, funext_iff, Function.comp_apply]
  rw [Measure.real_def, Measure.map_apply (measurable_indices a) (measurableSet_singleton x),
    hc, volume_pi_pi, ENNReal.toReal_prod]
  simp [volume_cell, pow_mul]

/-- Interpret a weighted site sum as an integral before taking a limit. -/
theorem integral_step (a : Spacing) (w : Config 2 n → ℝ) (X : (Fin n → Site) → ℝ)
    (hi : Integrable (fun y => w (position a ∘ indices a y) * X (indices a y))) :
    (∫ y, w (position a ∘ indices a y) * X (indices a y)) = gridSum a w X := by
  let F := fun x => w (position a ∘ x) * X x
  have hm := (measurable_indices (n := n) a).aemeasurable (μ := volume)
  have hF : Integrable F (volume.map (indices a)) :=
    (integrable_map_measure (measurable_of_countable F).aestronglyMeasurable hm).mpr hi
  change (∫ y, F (indices a y)) = _
  rw [← integral_map hm hF.aestronglyMeasurable, integral_countable hF]
  simp only [indices_mass, smul_eq_mul, gridSum, F]

private theorem step_norm_bound (a : Spacing) (y : Config 2 n) :
    ‖position a ∘ indices a y - y‖ ≤ a.val :=
  (pi_norm_le_iff_of_nonneg a.property.le).mpr fun i =>
    norm_latticePoint_translationSite_sub_le a.property (y i)

private theorem step_bound {w E : Config 2 n → ℝ}
    (hw : Continuous w) (hf : HasCompactSupport w) (he : LocallyIntegrable E) :
    ∃ H : Config 2 n → ℝ, Integrable H ∧
      ∀ a : Spacing, a.val ≤ 1 → ∀ y : Config 2 n, ∀ x : ℝ, ‖x‖ ≤ E y →
        ‖w (position a ∘ indices a y) * x‖ ≤ H y := by
  obtain ⟨R, hr⟩ := hf.isBounded.exists_norm_le
  obtain ⟨C, hc⟩ := hf.exists_bound_of_continuous hw
  let L := Metric.closedBall (0 : Config 2 n) (R + 1)
  refine ⟨L.indicator (fun y => C * E y), ?_, ?_⟩
  · rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact (he.integrableOn_isCompact (isCompact_closedBall _ _)).const_mul C
  intro a ha y x hx
  by_cases hy : y ∈ L
  · rw [Set.indicator_of_mem hy, norm_mul]
    exact mul_le_mul (hc _) hx (norm_nonneg _) ((norm_nonneg _).trans (hc y))
  have hn : position a ∘ indices a y ∉ tsupport w := by
    intro hm
    apply hy
    unfold L
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add (hr _ hm) ((step_norm_bound a y).trans ha))
  rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hn, zero_mul, norm_zero]

/-- Dominated convergence for cell lifts permits a singular limiting
density. The weight is sampled at the same sites as the kernel. -/
theorem gridSum_of_envelope {a : ℕ+ → Spacing} {w E g : Config 2 n → ℝ}
    {X : ℕ+ → (Fin n → Site) → ℝ}
    (ha : Tendsto (fun R => (a R).val) atTop (𝓝 0))
    (hw : Continuous w) (hf : HasCompactSupport w) (he : LocallyIntegrable E)
    (hb : ∀ᶠ R in atTop, ∀ᵐ y : Config 2 n, ‖X R (indices (a R) y)‖ ≤ E y)
    (ht : ∀ᵐ y : Config 2 n,
      Tendsto (fun R => X R (indices (a R) y)) atTop (𝓝 (g y))) :
    Tendsto (fun R => gridSum (a R) w (X R)) atTop (𝓝 (∫ y, w y * g y)) := by
  obtain ⟨H, hH, hs⟩ := step_bound hw hf he
  let U (R : ℕ+) (y : Config 2 n) := w (position (a R) ∘ indices (a R) y) * X R (indices (a R) y)
  have hm (R) : AEStronglyMeasurable (U R) volume :=
    ((measurable_of_countable (fun x => w (position (a R) ∘ x) * X R x)).comp
      (measurable_indices (a R))).aestronglyMeasurable
  have hU : ∀ᶠ R in atTop, ∀ᵐ y, ‖U R y‖ ≤ H y := by
    filter_upwards [hb, ha.eventually_le_const zero_lt_one] with R hR hr
    exact hR.mono fun y hy => hs _ hr y _ hy
  have hl : ∀ᵐ y, Tendsto (fun R => U R y) atTop (𝓝 (w y * g y)) := by
    filter_upwards [ht] with y hy
    have hy' := Stencil.tendsto_config ha (tendsto_const_nhds (x := y))
    exact ((hw.tendsto y).comp hy').mul hy
  apply (tendsto_integral_filter_of_dominated_convergence H
    (Eventually.of_forall hm) hU hH hl).congr'
  filter_upwards [hU] with R hR
  exact integral_step (a R) w (X R) (hH.mono' (hm R) hR)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
