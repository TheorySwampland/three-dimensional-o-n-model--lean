module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Report

/-! Comparison of the raw mesh errors before any exponent is chosen
for the speed estimate. The constants in the losses on the report and
smoothing scales can depend on the order of the magnetic word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete

open Filter Stress.Fixed.Construction
open Speed (spacing error)
open Equator.Peak.Wall (terminal)
open scoped Topology

variable {α κ ε ξ γ A B : ℝ}

/-- A power of the lattice spacing pays for both inverse powers. -/
theorem grid_loss (hα : 0 < α) (hκ : 0 < κ)
    (hδ : 1 / 200 * (α / 20) * κ < 1) (hξ : ξ < 1) (hA : 0 < A) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∀ᶠ t in atTop, (spacing t).val * reportScale α κ (terminal t) ^ (-A) * error ξ t ^ (-B)
      ≤ error ξ t ^ γ := by
  filter_upwards [report_lower hα hκ, error_power_le hδ one_half_pos hA,
    error_power_le hξ one_half_pos (add_pos_of_nonneg_of_pos hB hγ)] with t ht ha hb
  have hm := reportScale_pos α κ (terminal t)
  have he := Speed.error_pos ξ t
  have hp := ha.trans (Real.rpow_le_rpow (Speed.error_pos _ _).le ht hA.le)
  have hu : (spacing t).val = error 1 t ^ (1 / 2 : ℝ) * error 1 t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (Speed.error_pos _ _), add_halves, Real.rpow_one]
    simp [spacing, error]
  rw [hu, Real.rpow_neg hm.le, Real.rpow_neg he.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos he B), div_le_iff₀ (Real.rpow_pos_of_pos hm A)]
  rw [Real.rpow_add he] at hb
  have h₁ := Speed.error_pos 1 t
  exact (mul_le_mul hp hb (by positivity) (by positivity)).trans_eq (by ring)

/-- Mesh comparison, first-order lattice error and the remaining
positive smoothing power, all before absorption. -/
def loss (α κ ε A B ξ γ t : ℝ) : ℝ :=
  let h := reportScale α κ (terminal t)
  let ρ := error ξ t
  h ^ ε * ρ ^ (-B) + (spacing t).val * h ^ (-A) * ρ ^ (-B) + ρ ^ γ

theorem loss_le (hα : 0 < α) (hκ : 0 < κ) (hε : 0 < ε) (hA : 0 < A) (hB : 0 ≤ B)
    (hξ : 0 < ξ) (hδ : ξ < 1 / 200 * (α / 20) * κ) (hδ₁ : 1 / 200 * (α / 20) * κ < 1)
    (hγ : 0 < γ) :
    ∀ᶠ t in atTop, loss α κ ε A B ξ γ t ≤ error ξ t ^ (γ / 2) := by
  have he : Tendsto (error ξ) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop hξ)
  have hp := he.rpow_const (Or.inr (half_pos hγ).le)
  rw [Real.zero_rpow (half_pos hγ).ne'] at hp
  filter_upwards [grid_loss hα hκ hδ₁ (hδ.trans hδ₁) hA hB hγ,
    report_power_le (reportScale_bound hα hκ) hε hδ (γ + B),
    hp.eventually_le_const (show (0 : ℝ) < 1 / 3 by norm_num)] with t hg ht h
  have hρ := Speed.error_pos ξ t
  have hr : reportScale α κ (terminal t) ^ ε * error ξ t ^ (-B) ≤ error ξ t ^ γ := by
    rw [Real.rpow_neg hρ.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hρ B),
      ← Real.rpow_add hρ]
    exact ht
  have hz : 3 * error ξ t ^ γ ≤ error ξ t ^ (γ / 2) := by
    have hu := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hρ (γ / 2)).le
    rw [← Real.rpow_add hρ, add_halves] at hu
    linarith
  exact (add_le_add (add_le_add hr hg) le_rfl).trans (by linarith only [hz])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete
end
