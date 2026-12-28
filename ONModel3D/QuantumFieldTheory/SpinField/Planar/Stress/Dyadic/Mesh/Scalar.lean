module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Increment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combining the two displacement errors on a mirror

The two derivatives multiply a decay of order `1 + ε` and the single
derivative multiplies order `2 + ε`. Rounding the half-distance costs
only a fixed factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology

variable {r s : ℕ} {H ε C : ℝ}

/-- Loss from using the mirror at the rounded half-distance. -/
def shiftCost (C ε : ℝ) : ℝ := C * (3 ^ (2 + ε) + 3 ^ (1 + ε))

theorem shiftCost_pos (hC : 0 < C) (ε : ℝ) : 0 < shiftCost C ε := by
  unfold shiftCost
  positivity

private theorem half_radius (hs : 2 ≤ s) :
    (r : ℝ) / ((s / 2 : ℕ) : ℝ) ≤ 3 * (r / (s : ℝ)) := by
  have h₀ : 0 < s := by omega
  have ht : 0 < s / 2 := by omega
  have hu : (s : ℝ) ≤ 3 * ((s / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show s ≤ 3 * (s / 2) by omega)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg r : 0 ≤ (r : ℝ))]

theorem MomentDecay.shift {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {W : Site → Observable} {k : ℕ} (hd : MomentDecay ν r W k ε H)
    (hH : 0 ≤ H) (hε : 0 < ε) (hC : 0 < C)
    (hs : 2 ≤ s) (hk : k * r ≤ s / 2) (hr : 0 < r) :
    C / s * (∑ i : Fin 3, Shell.mirror ν (Root.first r W i) (s / 2)) +
      C * ((r : ℝ) / s) ^ 2 * ∑ u ∈ box r, Shell.mirror ν (W u) (s / 2) ≤
        shiftCost C ε * H * ((r : ℝ) / s) ^ (3 + ε) := by
  have hs' : 0 < s := by omega
  have ht := hd (s / 2) hk
  have hp := half_radius (r := r) hs
  have h₁ := ht.1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hp (by positivity : 0 ≤ 2 + ε)) (by positivity))
  have h₂ := ht.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hp (by positivity : 0 ≤ 1 + ε)) hH)
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C / s))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C * ((r : ℝ) / s) ^ 2))).trans_eq ?_
  have had : 0 < (r : ℝ) / s := by positivity
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) had.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) had.le,
    Real.rpow_add had 2, Real.rpow_add had 1, Real.rpow_add had 3,
    Real.rpow_one, Real.rpow_two,
    show ((r : ℝ) / s) ^ (3 : ℝ) = ((r : ℝ) / s) ^ 3 by norm_cast, shiftCost]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
