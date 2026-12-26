module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Power

/-! A multiplicative weight for a group of ordinary labels.
Only sites in the support of the group contribute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight

open NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram.XY.Current (ratePower_single ratePower_nonneg)

variable {I : Type} [Fintype I] {α β : I → ℝ}

def prod (α : I → ℝ) (p : I → ℕ) : ℝ := ∏ i, α i ^ p i

@[simp] theorem prod_zero (α : I → ℝ) : prod α 0 = 1 := by simp [prod]

@[simp] theorem prod_single [DecidableEq I] (α : I → ℝ) (i : I) :
    prod α (Pi.single i 1) = α i := ratePower_single α i

theorem prod_add (α : I → ℝ) (p n : I → ℕ) :
    prod α (p+n) = prod α p * prod α n := Sector.ratePower_add α p n

theorem prod_nonneg (hα : 0 ≤ α) (p : I → ℕ) : 0 ≤ prod α p :=
  ratePower_nonneg hα p

theorem prod_congr (p : I → ℕ) (h : ∀ i, p i ≠ 0 → α i = β i) :
    prod α p = prod β p := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : p i = 0
  · simp [hi]
  rw [h i hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight
end
