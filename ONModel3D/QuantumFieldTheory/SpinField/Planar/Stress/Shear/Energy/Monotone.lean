module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Energy.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity and endpoint control

The energy majorizes the normalized shear term. Its nonnegative
derivative gives an explicit upper bound at the right endpoint.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear

open Filter
open scoped Topology

variable {N H L N' H' : ℝ → ℝ} {Δ C r : ℝ}

namespace EnergyData

theorem rate_nonneg (h : EnergyData N H L N' H' Δ C)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) : 0 ≤ rate N H N' H' Δ C r :=
  (div_nonneg (h.atRadius r hr hr').2.2.2.2.1 (pow_nonneg hr.le 7)).trans
    (h.deficit_le_rate hr hr')

theorem continuousOn_energy (h : EnergyData N H L N' H' Δ C) :
    ContinuousOn (energy N H Δ C) (Set.Ioc 0 (1 / 4)) :=
  fun _ hx => (h.hasDerivAt_energy hx.1 hx.2).continuousAt.continuousWithinAt

theorem monotoneOn_energy (h : EnergyData N H L N' H' Δ C) :
    MonotoneOn (energy N H Δ C) (Set.Ioc 0 (1 / 4)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := rate N H N' H' Δ C)
    (convex_Ioc _ _) h.continuousOn_energy (fun x hx => ?_) (fun x hx => ?_)
  · exact (h.hasDerivAt_energy (interior_subset hx).1 (interior_subset hx).2).hasDerivWithinAt
  · exact h.rate_nonneg (interior_subset hx).1 (interior_subset hx).2

theorem normalized_le_energy (h : EnergyData N H L N' H' Δ C)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) : N r / r ^ 6 ≤ energy N H Δ C r := by
  obtain ⟨hn, hh, _⟩ := h.atRadius r hr hr'
  have hd : 0 < 4 * Δ - 2 := by linarith only [h.lower]
  have hc := h.constant
  unfold energy
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hn (le_add_of_nonneg_right (by positivity))) (by positivity)

theorem energy_nonneg (h : EnergyData N H L N' H' Δ C)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) : 0 ≤ energy N H Δ C r :=
  (div_nonneg (h.atRadius r hr hr').1 (pow_nonneg hr.le 6)).trans
    (h.normalized_le_energy hr hr')

end EnergyData

theorem energy_bound (h : EnergyData N H L N' H' Δ C) :
    ∃ B : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → N r / r ^ 6 ≤ B := by
  refine ⟨EnergyData.energy N H Δ C (1 / 4), fun r hr hr' => ?_⟩
  exact (h.normalized_le_energy hr hr').trans
    (h.monotoneOn_energy ⟨hr, hr'⟩ ⟨by norm_num, le_rfl⟩ hr')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear
end
