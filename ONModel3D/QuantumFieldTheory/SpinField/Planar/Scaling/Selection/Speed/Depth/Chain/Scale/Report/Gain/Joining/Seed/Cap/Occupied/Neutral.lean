module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Build
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix the contact allowance before choosing the neutral trajectory.
The bound includes a zero activity budget and is uniform in depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference
open scoped Classical

theorem reserve (A Z : ℝ) (b : ℕ) (hZ : 0 ≤ Z) :
    ∃ K, Uniform b A K ∧ ∃ θ ∈ Set.Ioc (0:ℝ) 1, 8*K*(2*(Z*θ)) ≤ 1 := by
  obtain ⟨K,hK⟩ := uniform A b
  let r := (8:ℝ)*K*(2*Z)
  have hr : 0 ≤ r := by unfold r; positivity
  have ht : 0 < r+1 := by positivity
  refine ⟨K,hK,(r+1)⁻¹,⟨inv_pos.mpr ht,inv_le_one_of_one_le₀ (by linarith only [hr])⟩,?_⟩
  calc
    _ = r*(r+1)⁻¹ := by unfold r; ring
    _ ≤ (r+1)*(r+1)⁻¹ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (inv_pos.mpr ht).le
    _ = 1 := mul_inv_cancel₀ ht.ne'

theorem neutral {V : Type} [NormedAddCommGroup V] {v : V} {s ρ R θ : ℝ}
    (hρ : ρ^2 ≤ 1/4) (hs : 0 ≤ s) (hr : s ≤ 5*R*θ) (j : ℕ)
    (hv : ‖v‖ ≤ (ρ^2)^j*s) : ‖v‖ ≤ 5*R*θ*(1/4)^j := by
  rw [mul_comm (5*R*θ)]
  exact hv.trans (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hρ j) hr hs
    (pow_nonneg (by norm_num) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
