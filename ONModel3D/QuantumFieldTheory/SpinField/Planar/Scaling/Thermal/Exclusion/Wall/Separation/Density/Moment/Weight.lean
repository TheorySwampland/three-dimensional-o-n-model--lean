module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Settled

/-! A nonnegative integrable insertion followed by a finite list of
readings. The limiting event may be discontinuous on a null set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {k : ℕ}
    {P : ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    {E : Set (Fin k → ℝ)} {ε : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ℝ} {Y : Ω → (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}

structure Weight (ν : Measure Ω) (F : Ω → ℝ) : Prop where
  meas : Measurable F
  nonneg : ∀ σ, 0 ≤ F σ
  finite : Integrable F ν

namespace Weight

variable (hf : Weight ν F)

def law (hf : Weight ν F) (Y : Ω → (Fin k → ℝ)) : FiniteMeasure (Fin k → ℝ) := by
  have h : IsFiniteMeasure (ν.withDensity (fun σ => ENNReal.ofReal (F σ))) := by
    refine isFiniteMeasure_withDensity ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hf.finite (.of_forall hf.nonneg)]
    exact ENNReal.ofReal_ne_top
  exact ⟨(ν.withDensity (fun σ => ENNReal.ofReal (F σ))).map Y,inferInstance⟩

theorem integral (hy : Measurable Y) (hg : Measurable g) :
    (∫ x, g x ∂(hf.law Y).toMeasure) = ∫ σ, F σ * g (Y σ) ∂ν := by
  change (∫ x, g x ∂(ν.withDensity (fun σ => ENNReal.ofReal (F σ))).map Y) = _
  rw [integral_map hy.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf.meas.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf.nonneg _),smul_eq_mul]

theorem integrable (hy : Measurable Y) (hg : Measurable g)
    (hi : Integrable (fun σ => F σ * g (Y σ)) ν) :
    Integrable g (hf.law Y).toMeasure := by
  change Integrable g ((ν.withDensity (fun σ => ENNReal.ofReal (F σ))).map Y)
  rw [integrable_map_measure hg.aestronglyMeasurable hy.aemeasurable,
    integrable_withDensity_iff hf.meas.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (hf.nonneg _),mul_comm] using hi

theorem probability (hy : Measurable Y) (hm : MeasurableSet E) :
    (hf.law Y).toMeasure.real E =
      ∫ σ, F σ * E.indicator (fun _ => (1:ℝ)) (Y σ) ∂ν := by
  rw [← integral_indicator_one hm]
  exact hf.integral hy (measurable_const.indicator hm)

theorem settled (hy : Measurable Y)
    (he : ∀ᵐ σ ∂ν, ∀ᶠ y in 𝓝 (Y σ), y ∈ E ↔ Y σ ∈ E) :
    Settled (hf.law Y).toMeasure E := by
  let U := {x | ∀ᶠ y in 𝓝 x, y ∈ E ↔ x ∈ E}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change ∀ᶠ z in 𝓝 x, z ∈ U
    have ha : ∀ᶠ y in 𝓝 x, y ∈ E ↔ x ∈ E := hx
    filter_upwards [ha,eventually_eventually_nhds.mpr ha] with z hz hz'
    exact hz'.mono fun y hy' => hy'.trans hz.symm
  change ∀ᵐ x ∂(ν.withDensity (fun σ => ENNReal.ofReal (F σ))).map Y,
    ∀ᶠ y in 𝓝 x, y ∈ E ↔ x ∈ E
  rw [ae_map_iff hy.aemeasurable ho.measurableSet]
  exact (withDensity_absolutelyContinuous ν _).ae_le he

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
