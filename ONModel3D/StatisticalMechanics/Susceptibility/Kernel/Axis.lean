module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Mixing
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Ward
public import ONModel3D.StatisticalMechanics.Susceptibility.Scale.Definition

/-! The transverse coordinate is a centered reading of the reflection-positive
field state. This gives the monotonicity, pointwise majorization and axis
summation needed in the time-window argument, response/slice.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter MeasureTheory ProbabilityTheory PhaseDiagram
open PhaseDiagram.Decay (axis)
open PhaseDiagram.Decay.Radial (rad)
open PhaseDiagram.Decay.Product.Axis (IsReading continuous_component)
open Stiffness.Slab (fieldKernel)
open ExternalField (selectedState selectedState_spec)

variable {N : ℕ+} {β h : ℝ} {i j : Fin N}

theorem reading (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    IsReading (selectedState N β (ExternalField.unit i) h)
      (fun s => s.val j) (fieldKernel β i j h) := by
  let ν := selectedState N β (ExternalField.unit i) h
  have hs : IsTranslationInvariant ν := (selectedState_spec hN hβ (ExternalField.unit i) hh).stationary
  refine ⟨reflected hN hβ hh i, continuous_component j, fun x y => ?_, nonneg hN hij hβ hh⟩
  have hc (z : Site) : Continuous fun σ : SpinConfiguration N => (σ z).val j :=
    (continuous_component j).comp (continuous_apply z)
  have hL (z : Site) : MemLp (fun σ : SpinConfiguration N => (σ z).val j) 2 ν.toMeasure :=
    (hc z).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hm : (∫ σ, (σ y).val j ∂ν.toMeasure) = 0 := by
    have h0 := integral_map (μ := ν.toMeasure) (hs y).aemeasurable (hc 0).aestronglyMeasurable
    rw [(hs y).map_eq] at h0
    simp only [add_zero] at h0
    exact h0.symm.trans ((magnetization_apply ν j).symm.trans (transverse_zero hN hij hβ hh))
  rw [covariance_comm, covariance_eq_sub (hL y) (hL x), hm, zero_mul, sub_zero]
  have h1 := integral_map (μ := ν.toMeasure) (hs y).aemeasurable
    (show Continuous fun σ : SpinConfiguration N => (σ 0).val j * (σ (x-y)).val j from
      (hc 0).mul (hc _)).aestronglyMeasurable
  rw [(hs y).map_eq] at h1
  simp only [add_zero, add_sub_cancel] at h1
  exact h1.symm

theorem le_axis (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) (x : Site) :
    fieldKernel β i j h x ≤ fieldKernel β i j h (axis (rad x)) := by
  obtain ⟨k, hk⟩ := Decay.Radial.exists_rad x
  rw [← hk]
  exact (reading hN hij hβ hh).le_coord x k

theorem axis_sum : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β h : ℝ} {i j : Fin N},
    2 ≤ N.val → i ≠ j → 0 < β → 0 < h → ∀ R : ℕ,
      (∑ u ∈ Finset.range (R + 1), (1 + (u : ℝ)) ^ 2 * fieldKernel β i j h (axis u)) ≤
        C * ∑' x, fieldKernel β i j h x := by
  obtain ⟨C, hC, hc⟩ := Decay.Product.Axis.IsReading.axisSum_le
  refine ⟨C, hC, ?_⟩
  intro N β h i j hN hij hβ hh R
  exact (hc (reading hN hij hβ hh) R).trans (mul_le_mul_of_nonneg_left
    ((summable hN hij hβ hh).sum_le_tsum (box R) fun x _ => nonneg hN hij hβ hh x) hC.le)

theorem scale_input : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} {β h : ℝ} {i j : Fin N},
    2 ≤ N.val → i ≠ j → 0 < β → 0 < h → ∀ {s : ℝ}, (∑' x, fieldKernel β i j h x) = s →
      Scale.Input (fieldKernel β i j h) C s := by
  obtain ⟨C, hC, hc⟩ := axis_sum
  refine ⟨C, hC, ?_⟩
  rintro N β h i j hN hij hβ hh _ rfl
  exact ⟨nonneg hN hij hβ hh, summable hN hij hβ hh, rfl, (reading hN hij hβ hh).antitone,
    le_axis hN hij hβ hh, hc hN hij hβ hh⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
