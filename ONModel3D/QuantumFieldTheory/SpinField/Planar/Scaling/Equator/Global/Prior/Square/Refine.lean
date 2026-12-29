module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym

/-! # Relative entropy along refining records

The relative entropy of the records increases to the relative entropy
of the full laws when the records generate the whole sigma algebra.
The upper bound is data processing. The lower bound is Fatou's lemma
for the conditional densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square

open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} [IsFiniteMeasure μ]
  [IsFiniteMeasure ν] {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)] {g : ∀ k, Ω → X k}

private theorem record_formula (hac : μ ≪ ν) (hg : ∀ k, Measurable (g k)) (k : ℕ) :
    klDiv (μ.map (g k)) (ν.map (g k)) =
      ∫⁻ x, ENNReal.ofReal (klFun ((μ.map (g k)).rnDeriv (ν.map (g k)) (g k x)).toReal) ∂ν := by
  rw [klDiv_eq_lintegral_klFun_of_ac (hac.map (hg k)), lintegral_map (by fun_prop) (hg k)]

theorem refine_limit (hac : μ ≪ ν) (hg : ∀ k, Measurable (g k))
    (hm : Monotone fun k => MeasurableSpace.comap (g k) inferInstance)
    (hs : mΩ ≤ ⨆ k, MeasurableSpace.comap (g k) inferInstance) :
    Tendsto (fun k => klDiv (μ.map (g k)) (ν.map (g k))) atTop (𝓝 (klDiv μ ν)) := by
  let F : Filtration ℕ mΩ :=
    ⟨fun k => MeasurableSpace.comap (g k) inferInstance, hm, fun k => (hg k).comap_le⟩
  let f : Ω → ℝ := fun x => (μ.rnDeriv ν x).toReal
  have hf : Measurable f := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have he : ⨆ k, F k = mΩ := le_antisymm (iSup_le F.le) hs
  have hc : ν[f | ⨆ k, F k] = f := by
    refine condExp_of_stronglyMeasurable (iSup_le F.le) ?_ Measure.integrable_toReal_rnDeriv
    rw [he]
    exact hf.stronglyMeasurable
  have ht := MeasureTheory.tendsto_ae_condExp (ℱ := F) (μ := ν) f
  rw [hc] at ht
  have hd : ∀ᵐ x ∂ν, ∀ k, ((μ.map (g k)).rnDeriv (ν.map (g k)) (g k x)).toReal =
      (ν[f | F k]) x := ae_all_iff.mpr fun k => toReal_rnDeriv_map hac (hg k)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · rw [klDiv_eq_lintegral_klFun_of_ac hac]
    simp only [record_formula hac hg]
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le fun k => ?_)
    · filter_upwards [ht, hd] with x hx hy
      simp only [hy]
      exact (((ENNReal.continuous_ofReal.comp continuous_klFun).tendsto _).comp hx).liminf_eq.ge
    · exact ENNReal.measurable_ofReal.comp (measurable_klFun.comp
        ((Measure.measurable_rnDeriv _ _).comp (hg k)).ennreal_toReal)
  · exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun k => klDiv_map_le μ ν (hg k))

/-- Relative entropy of two laws on a finite set. -/
theorem finite_relative {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α β : Measure Y} [IsProbabilityMeasure α] [IsProbabilityMeasure β] (h : α ≪ β) :
    (klDiv α β).toReal =
      ∑ p, α.real {p} * (Real.log (α.real {p}) - Real.log (β.real {p})) := by
  rw [toReal_klDiv_of_measure_eq h (by simp), integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_eq_mul]
  rcases eq_or_ne (α.real {p}) 0 with h0 | h0
  · rw [h0, zero_mul, zero_mul]
  have hr : α.rnDeriv β p * β {p} = α {p} := by
    rw [← Measure.setLIntegral_rnDeriv h {p}, lintegral_singleton]
  have hr' : (α.rnDeriv β p).toReal * β.real {p} = α.real {p} := by
    rw [measureReal_def, measureReal_def, ← hr, ENNReal.toReal_mul]
  have h₁ : (α.rnDeriv β p).toReal ≠ 0 := fun h' => h0 (by rw [← hr', h', zero_mul])
  have h₂ : β.real {p} ≠ 0 := fun h' => h0 (by rw [← hr', h', mul_zero])
  rw [llr, ← hr', Real.log_mul h₁ h₂, add_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square
end
