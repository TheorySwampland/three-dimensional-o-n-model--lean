module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Weight
import Mathlib.Tactic.Positivity

/-! Carry the single-site estimate without changing its window, exponent or constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {σ δ K : ℝ} {t : ℂ}
    {f : ℂ → ℂ} {Z : Tilt A} {T : ℕ → Tilt A} {v : A → ℂ → ℂ}

def samples (σ : ℝ) (T : ℕ → Tilt A) := fun i => trial σ (T i)

theorem weights (hσ : |σ| ≤ 1) (hv : ∀ a, AnalyticAt ℂ (v a) 0) (hw : Weights T v) :
    Weights (samples σ T) (fun a => pull σ (v a)) := by
  intro k
  obtain ⟨C,hC,c,hc,h⟩ := hw (k/2)
  refine ⟨C,hC,c,hc,?_⟩
  filter_upwards [h] with i hi n hn x hx a
  change |jet (pull σ ((T i).u x a)) k - jet (pull σ (v a)) k| ≤ _
  rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with he|he
  · rw [he,even ((T i).analytic _ _),even (hv a),← mul_sub,abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hσ)).trans (hi n hn x hx a)
  rw [he,odd ((T i).analytic _ _),odd (hv a),sub_zero,abs_zero]
  positivity

theorem paid (Z : Tilt A) (σ y : ℝ) (i : Site) (a : A) :
    (trial σ Z).u i a y = Z.u i a (σ*y^2 : ℝ) := by
  change Z.u i a (path σ y) = _
  rw [path_real]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic
end
