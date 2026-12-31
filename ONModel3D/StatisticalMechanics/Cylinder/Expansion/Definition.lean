module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Height
import Mathlib.Tactic

/-! Frequencies in units of the short side, and their phases on the
shortest signed lifts of the three periodic coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion

open Shape (Frequency Box)
open Stiffness.Slab (lift)

def mode (M : ℕ) (k : Frequency) : Fin 3 → ℝ :=
  ![(k.1 : ℝ) / M, (k.2 0 : ℝ), (k.2 1 : ℝ)]

def angle (L : ℕ+) (M : ℕ) [NeZero M] (k : Frequency) (x : Box L M) (i : Fin 3) :=
  2 * Real.pi / (L.val : ℝ) * mode M k i * (lift x i : ℝ)

theorem mode_le {M : ℕ} [NeZero M] (i : Fin 3) (k : Frequency) :
    |mode M k i| ≤ Shape.height k := by
  fin_cases i
  · change |(k.1 : ℝ) / M| ≤ _
    rw [abs_div, Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast NeZero.pos M)).trans (Shape.time_height k)
  · exact Shape.space_height k 0
  exact Shape.space_height k 1

theorem wave (M : ℕ) (k : Frequency) :
    (∑ i, (2 * Real.pi)^2 * (mode M k i)^2) = Shape.wave M k := by
  simp [Shape.wave, mode, Fin.sum_univ_succ]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion
end
