module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Definition
import Mathlib.Tactic.Linarith

/-! Iteration of the comparison on nested free cubes in one row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

variable {β : ℝ}

private theorem descend {r g : ℕ} {A : ℝ} {f : Observable} (hf : Test r f)
    (hA : 0 ≤ A)
    (h : ∀ k : ℕ, r ≤ 2 * k → k ≤ r → average β k f ≤ A + (1 / 2) * average β (k - g) f)
    (N k : ℕ) (hk : k ≤ r) (hgap : r + 2 * (N * g) ≤ 2 * k) :
    average β k f ≤ 2 * A + (1 / 2) ^ N := by
  induction N generalizing k with
  | zero =>
    rw [pow_zero]
    exact (average_le_one hf k).trans (le_add_of_nonneg_left (by positivity))
  | succ N ih =>
    rw [Nat.succ_mul N g] at hgap
    have he := ih (k - g) (by omega) (by omega)
    refine (h k (by omega) hk).trans ?_
    rw [pow_succ]
    linarith only [he]

theorem iterate {r N m g : ℕ} {c C ζ H : ℝ} {f : Observable}
    (hf : Test r f) (hC : 0 ≤ C)
    (hgap : 2 * (N * g) ≤ r) (hcost : edgeCost ζ C r g m ≤ 1 / 2)
    (h : ∀ k : ℕ, r ≤ 2 * k → k ≤ r →
      average β k f ≤ faceCost c C r m H + edgeCost ζ C r g m * average β (k - g) f) :
    average β r f ≤ 2 * faceCost c C r m H + (1 / 2) ^ N := by
  refine descend (g := g) (A := faceCost c C r m H) hf (mul_nonneg hC
      (exp_pos _).le) ?_ N r le_rfl (by omega)
  intro k hk hk'
  exact (h k hk hk').trans (add_le_add_right
    (mul_le_mul_of_nonneg_right hcost (average_nonneg hf _)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
