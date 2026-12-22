module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free

/-! Read a finite XY graph insertion on the original spin configuration.
The limiting distribution is always the free state at the same temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open scoped Topology

variable {β : ℝ} (hβ : 0 ≤ β)

theorem freeGraph_real (Λ : Finset Site) (p : Charge ↥Λ) :
    fourier (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling p =
      ∫ σ, re (p (fun v => point (σ v.val))) ∂(freeLaw β Λ).toMeasure := by
  rw [freeGraph_fourier,← readings_charge_one,readings]
  apply integral_congr_ae
  filter_upwards with σ
  change re (p (fun v => point (σ v.val)) * 1) = _
  rw [mul_one]

include hβ in
theorem tendsto_real {f : SpinConfiguration 2 → Circle} (hf : Continuous f) :
    Tendsto (fun n => ∫ σ, re (f σ) ∂(freeLaw β (box n)).toMeasure) atTop
      (𝓝 (∫ σ, re (f σ) ∂(freeState β).toMeasure)) :=
  ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,continuous_re.comp hf⟩ : C(SpinConfiguration 2,ℝ))).tendsto _).comp
    (tendsto_freeLaw hβ eventually_subset_box)

theorem charge_div_apply {I : Type} (p r : Charge I) (z : I → Circle) :
    (p / r) z = p z / r z := rfl

theorem evaluation_apply {I : Type} (a : I) (z : I → Circle) : evaluation a z = z a := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch
end
