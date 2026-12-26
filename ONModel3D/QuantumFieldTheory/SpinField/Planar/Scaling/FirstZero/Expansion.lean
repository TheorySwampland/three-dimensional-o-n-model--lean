module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Exponential
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Expansion.Double

/-! At each positive charge the sum over negative charges has a
single surviving term. The resulting series uses the square of the
common field amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Collision
open List (replicate)

variable {μ : FieldLaw 2} {A : Source}

private theorem unbalanced (hm : RegularLaw μ) (ha : Valid A) {m n : ℕ} (h : m ≠ n) :
    moment μ (replicate m (A 0)) (replicate n (A 1)) = 0 := by
  let x : Label := ⟨A 0, ha 0⟩
  let y : Label := ⟨A 1, ha 1⟩
  simpa only [table, List.map_replicate, x, y] using
    hm.stable.symmetric.neutral (replicate m x) (replicate n y) (by simpa using h)

theorem hasSum_generator (hm : RegularLaw μ) (ha : Valid A) (t : ℂ) :
    HasSum (fun k => coefficient μ A k * (t ^ 2) ^ k) (generator μ A t) := by
  have hs := hasSum_generator_double (t := t) (exp_integrable hm ha ‖t‖)
  refine hs.prod_fiberwise fun k => ?_
  refine (hasSum_ite_eq k (coefficient μ A k * (t ^ 2) ^ k)).congr_fun fun n => ?_
  by_cases he : n = k
  · subst n
    rw [ite_eq_left rfl, coefficient, ← pow_mul, Nat.mul_comm, pow_mul]
    ring
  · simp only [ite_eq_right he, unbalanced hm ha (Ne.symm he), zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
