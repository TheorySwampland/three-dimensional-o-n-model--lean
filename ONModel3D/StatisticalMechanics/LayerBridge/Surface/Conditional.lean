module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Panel

/-! Compare the true conditional law of a retained square with the
middle-row density after removing its side wall, os/vector/surface.md,
lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory Prism
open Separation (gate_middle center_apply center_ratio)

variable {N : ℕ+} {β : ℝ}

theorem Panel.update_bounds (P : Panel) (hβ : 0 ≤ β) (σ : SpinConfiguration N)
    (F : C(Pattern N P.base,ℝ)) (hf : ∀ x, 0 ≤ F x) :
    let q := ∫ x, F x * P.density hβ σ x ∂reference N P.base
    let p := ∫ τ, F (P.row τ) ∂(updateLaw β P.interior σ).toMeasure
    p ≤ Real.exp (P.expense β) * q ∧ q ≤ Real.exp (P.expense β) * p := by
  intro q p
  let G : C(SpinConfiguration N,ℝ) := ⟨fun τ => F (P.row τ), F.continuous.comp P.continuous_row⟩
  have hG (τ) : 0 ≤ G τ := hf _
  have hj := neighborhood_inner P.k P.L P.t (2*P.r)
  have he : (∫ η, G (fillRegion P.interior σ η) * gateDensity β P.interior P.slab σ η
      ∂reference N P.interior) = q := by
    unfold q Panel.density
    rw [← spin_ρ N P.base hβ, ← center_apply, center_ratio, spin_ρ]
    exact gate_middle hβ P.flat P.t P.r σ F
  rw [← he]
  refine ⟨integral_update_le_gate β P.interior_subset hj G hG σ, ?_⟩
  have hp : p = ∫ η, G (fillRegion P.interior σ η) * conditionalDensity β P.interior σ η
      ∂reference N P.interior := by
    change (∫ τ, G τ ∂(updateLaw β P.interior σ).toMeasure) = _
    simp only [integral_updateLaw, resample, finiteExpectation, conditionalDensity,
      ← mul_div_assoc, integral_div]
  have hc : Continuous (fun η => G (fillRegion P.interior σ η) *
      conditionalDensity β P.interior σ η) :=
    (G.continuous.comp (continuous_fill P.interior σ)).mul
      ((continuous_weight β P.interior (fun x => (σ x).val)).div_const _)
  rw [hp, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun η => mul_nonneg (hG _) (gateDensity_pos β P.interior P.slab σ η).le)
    ((hc.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) ?_
  exact ae_of_all _ fun η => (mul_le_mul_of_nonneg_left
    (gate_le_conditional β P.interior_subset hj σ η) (hG _)).trans_eq (mul_left_comm _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
