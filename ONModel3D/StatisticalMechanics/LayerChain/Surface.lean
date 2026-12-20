module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Boundary
import Mathlib.Tactic.Ring

/-! Surface error in the logarithm of the window density,
center-plane/short.md, lines 14–20. Compare first with a fixed exterior
and then discard the shell bonds of that conditional density. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory PhaseDiagram.Pressure PhaseDiagram.Infrared

variable {N : ℕ+}

theorem abs_log_windowDensity_sub_le (β : ℝ) (r : ℕ)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) (η : Pattern N (box (r+1))) :
    |Real.log (windowDensity N (box (r+1)) (β, μ) η) -
      Real.log (windowDensity N (box (r+1)) (β, ν) η)| ≤
      248 * |β| * ((box (r+1) \ box r).card : ℝ) := by
  have h (ρ τ : ProbabilityMeasure (SpinConfiguration N)) :
      Real.log (windowDensity N (box (r+1)) (β, ρ) η) -
        Real.log (windowDensity N (box (r+1)) (β, τ) η) ≤
        248 * |β| * ((box (r+1) \ box r).card : ℝ) := by
    have he := Real.log_le_log (windowDensity_pos β ρ η) (windowDensity_le β r ρ τ η)
    rw [Real.log_mul (Real.exp_pos _).ne' (windowDensity_pos β τ η).ne', Real.log_exp] at he
    exact sub_le_iff_le_add.mpr he
  exact abs_sub_le_iff.mpr ⟨h μ ν, h ν μ⟩

theorem log_windowDensity_surface (β : ℝ) (r : ℕ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (σ τ : SpinConfiguration N) :
    |Real.log (windowDensity N (box (r+1)) (β, μ) (fun i => σ i.val)) -
      (β * energy N (core r) σ - Real.log (Z β (box (r+1)) τ))| ≤
      310 * |β| * ((box (r+1) \ box r).card : ℝ) := by
  let ν : ProbabilityMeasure (SpinConfiguration N) := ⟨Measure.dirac τ, inferInstance⟩
  let η : Pattern N (box (r+1)) := fun i => σ i.val
  have he : windowDensity N (box (r+1)) (β, ν) η = conditionalDensity β (box (r+1)) τ η :=
    integral_dirac (fun s => conditionalDensity β (box (r+1)) s η) τ
  have hf : fillRegion (box (r+1)) σ η = σ := by
    funext x
    simp [fillRegion, η]
  have hc : |Real.log (windowDensity N (box (r+1)) (β, ν) η) -
      (β * energy N (core r) σ - Real.log (Z β (box (r+1)) τ))| ≤
      |β| * (62 * ((box (r+1) \ box r).card : ℝ)) := by
    rw [he]
    change |Real.log (weight β (box (r+1)) (fun x => (τ x).val) η / Z β (box (r+1)) τ) - _| ≤ _
    rw [weight_energy, Real.log_div (Real.exp_pos _).ne' (Z_pos _ _ _).ne', Real.log_exp,
      energy_split, energy_core_eq r τ σ η, hf, mul_add, sub_sub_sub_cancel_right,
      add_sub_cancel_right, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_energy_le _ _).trans (shell_card_le_boundary r)) (abs_nonneg _)
  refine (abs_sub_le _ _ _).trans
    ((add_le_add (abs_log_windowDensity_sub_le β r μ ν η) hc).trans_eq ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
