module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueExterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.RedProjection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Insert an invariant event of a stationary extension. Project it to the
blue counts, move the approximating cylinders outside the box, then let
the box grow. Applying the bound also to the complement fixes the answer
on the event without any ergodicity assumption on blue currents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace XY
namespace Current

variable {β : ℝ} {F : Counts → ℝ}

theorem blue_invariant_box_lower (hβ : 0 ≤ β) (hm : Measurable F)
    (hb : ∀ᵐ m ∂(limitLaw .blue hβ).toMeasure, F m ∈ Set.Icc (0:ℝ) 1)
    (hi : ∀ a, F ∘ shiftCounts a =ᵐ[(limitLaw .blue hβ).toMeasure] F)
    {Λ : Finset Site} (e : ↥(internalBonds Λ)) :
    β * readings (freeLaw β Λ) (bondValue 2 e.val) *
        (∫ m, F m ∂(limitLaw .blue hβ).toMeasure) ≤
      ∫ m, F m * (count m e.val : ℝ) ∂(limitLaw .blue hβ).toMeasure := by
  let ν := (limitLaw .blue hβ).toMeasure
  obtain ⟨f,hl,ho,hf,hlim⟩ := exists_outside_counts_ae (limitLaw_stationary .blue hβ) hm hb hi Λ
  have ht : Tendsto (fun n => ∫ m, f n m ∂ν) atTop (𝓝 (∫ m, F m ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hl n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun m => ?_) hlim
    rw [Real.norm_of_nonneg (hf n m).1]
    exact (hf n m).2
  have hu : Tendsto (fun n => ∫ m, f n m * (count m e.val : ℝ) ∂ν) atTop
      (𝓝 (∫ m, F m * (count m e.val : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun m => (count m e.val : ℝ))
      (fun n => ((hl n).measurable.mul (measurable_bondCount e.val)).aestronglyMeasurable)
      (limitLaw_count .blue hβ e.val).1 (fun n => Eventually.of_forall fun m => ?_)
      (hlim.mono fun _ h => h.mul_const _)
    rw [Real.norm_of_nonneg (mul_nonneg (hf n m).1 (Nat.cast_nonneg _))]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hf n m).2
  exact le_of_tendsto_of_tendsto' (ht.const_mul _) hu
    fun n => blue_limit_lower .blue hβ e (hl n) (hf n) (ho n)

theorem blue_invariant_lower (hβ : 0 ≤ β) (hm : Measurable F)
    (hb : ∀ᵐ m ∂(limitLaw .blue hβ).toMeasure, F m ∈ Set.Icc (0:ℝ) 1)
    (hi : ∀ a, F ∘ shiftCounts a =ᵐ[(limitLaw .blue hβ).toMeasure] F) (e : LatticeBond) :
    β * readings (freeState β) (bondValue 2 e) *
        (∫ m, F m ∂(limitLaw .blue hβ).toMeasure) ≤
      ∫ m, F m * (count m e : ℝ) ∂(limitLaw .blue hβ).toMeasure := by
  have ht := (continuous_readings_test (bondValue 2 e)).continuousAt.tendsto.comp
    (tendsto_freeLaw hβ (Ω := id) (fun S => eventually_ge_atTop S))
  refine le_of_tendsto_of_tendsto ((ht.const_mul β).mul_const _) tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop ({e.1,target e} : Finset Site)] with Λ h
  have he : e ∈ internalBonds Λ := mem_internal.mpr ⟨h (by simp),h (by simp)⟩
  exact blue_invariant_box_lower hβ hm hb hi ⟨e,he⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {τ : Site → Ω → Ω} {r : Ω → Counts} {s : Set Ω}

theorem blue_setIntegral_count_lower (hβ : 0 ≤ β)
    (ht : ∀ a, MeasurePreserving (τ a) μ μ)
    (hr : MeasurePreserving r μ (limitLaw .blue hβ).toMeasure)
    (hc : ∀ a, shiftCounts a ∘ r =ᵐ[μ] r ∘ τ a)
    (hs : MeasurableSet s) (hi : ∀ a, τ a ⁻¹' s =ᵐ[μ] s) (e : LatticeBond) :
    μ.real s * (β * readings (freeState β) (bondValue 2 e)) ≤
      ∫ ω in s, (count (r ω) e : ℝ) ∂μ := by
  let ν := (limitLaw .blue hβ).toMeasure
  have hb : ∀ᵐ m ∂ν, eventDensity μ s r ν m ∈ Set.Icc (0:ℝ) 1 :=
    (eventDensity_le_one hr s).mono fun m h => ⟨eventDensity_nonneg μ s r ν m,h⟩
  have h := blue_invariant_lower hβ (measurable_eventDensity μ s r ν) hb
    (fun a => eventDensity_invariant (ht a) (limitLaw_stationary .blue hβ a)
      hr.measurable (hc a) hs (hi a)) e
  rw [integral_eventDensity hr s,integral_eventDensity_mul hr s (measurable_bondCount e),
    mul_comm _ (μ.real s)] at h
  exact h

theorem blue_setIntegral_count (hβ : 0 ≤ β) (ht : ∀ a, MeasurePreserving (τ a) μ μ)
    (hr : MeasurePreserving r μ (limitLaw .blue hβ).toMeasure)
    (hc : ∀ a, shiftCounts a ∘ r =ᵐ[μ] r ∘ τ a)
    (hs : MeasurableSet s) (hi : ∀ a, τ a ⁻¹' s =ᵐ[μ] s) (e : LatticeBond) :
    (∫ ω in s, (count (r ω) e : ℝ) ∂μ) =
      μ.real s * (β * readings (freeState β) (bondValue 2 e)) := by
  refine le_antisymm ?_ (blue_setIntegral_count_lower hβ ht hr hc hs hi e)
  have hn := blue_setIntegral_count_lower hβ ht hr hc hs.compl (fun a => (hi a).compl) e
  have h := limitLaw_count .blue hβ e
  rw [← hr.map_eq,integrable_map_measure (measurable_bondCount e).aestronglyMeasurable
    hr.measurable.aemeasurable,integral_map hr.measurable.aemeasurable
      (measurable_bondCount e).aestronglyMeasurable] at h
  have hv : Integrable (fun ω => (count (r ω) e : ℝ)) μ := h.1
  have he : (∫ ω, (count (r ω) e : ℝ) ∂μ) = β * readings (freeState β) (bondValue 2 e) := h.2
  rw [setIntegral_compl hs hv,he,probReal_compl_eq_one_sub hs,sub_mul,one_mul] at hn
  exact (sub_le_sub_iff_left _).mp hn

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
