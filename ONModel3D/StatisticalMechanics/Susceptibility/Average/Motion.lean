module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Endpoint
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Tail

/-! After reversal the original prefix follows an added positive leg up to its
first field edge. Each such term is part of the full charge one degree higher. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open Sector
open Transfer

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
  {q : V → ℝ}

/-- Either end at a field leg or take one more physical jump. -/
theorem moving_step (x : V) (k : ℕ) (hq : 0 ≤ q) (y : V) :
    R.moving x k y q =
      R.f y / 2 * hold y (R.sealed x k) q + Transfer.step R.base (R.moving x k) y q := by
  have h := tagged_step R.graph _ (extend_nonneg hq) (Pi.single (some x) k)
    (Pi.single none (k+1)) (some y)
  rw [Pi.single_eq_of_ne (by simp : some y ≠ none), Nat.cast_zero, zero_mul, zero_add,
    R.jump_split] at h
  simp only [← extend_update] at h
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · refine congrArg (_ * ·) (intervalIntegral.integral_congr fun t ht => ?_)
    change t ∈ Set.uIcc (0:ℝ) (q y) at ht
    rw [Set.uIcc_of_le (show 0 ≤ q y from hq y)] at ht
    exact R.moving_ghost x k (update_nonneg hq y ht.1)
  · rw [step_eval]
    rfl

theorem moving_twice (x : V) (k : ℕ) (hq : 0 ≤ q) (y : V) :
    load R.f (R.sealed x k) y q + Transfer.step R.base ((2:ℝ) • R.moving x k) y q =
      ((2:ℝ) • R.moving x k) y q := by
  rw [map_smul]
  simp only [load, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [R.moving_step x k hq y]
  ring

theorem paths_moving (x : V) (k n : ℕ) (hq : 0 ≤ q) :
    paths R.base n (load R.f (R.sealed x k)) x q ≤ 2 * R.sealed x (k+1) q := by
  have h := paths_le R.base (F := load R.f (R.sealed x k))
    (G := (2:ℝ) • R.moving x k) n hq
    (fun y r _ _ => mul_nonneg zero_le_two (R.moving_nonneg x k y r))
    (fun y _ hr _ => (R.moving_twice x k hr y).le) x
  rw [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, moving_self] at h
  exact h

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
