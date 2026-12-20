module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Wave
import Mathlib.Tactic.FinCases

/-! Orthogonality of the lattice waves, ising-ii/random.md, lines 116–132. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open MeasureTheory Real

theorem integral_wave (x : Site) :
    (∫ p, wave x p ∂grid) = if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · simp [hx, wave_zero]
  rw [ite_eq_right hx, grid, integral_prod (wave x)
    ((continuous_wave x).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [wave, phase_eq, integral_cos_phase]
  by_cases h₂ : x 2 = 0
  · simp only [ite_eq_left h₂]
    have hc : Continuous (fun p : Angle × Angle =>
        cos ((x 1 : ℝ) * p.2.val + (x 0 : ℝ) * p.1.val)) := by fun_prop
    rw [integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp only [integral_cos_phase]
    by_cases h₁ : x 1 = 0
    · have h₀ : x 0 ≠ 0 := by
        intro h
        exact hx (funext fun i => by fin_cases i <;> assumption)
      simpa [h₁, h₀] using integral_cos_phase (x 0) 0
    · simp [h₁]
  · simp [h₂]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
