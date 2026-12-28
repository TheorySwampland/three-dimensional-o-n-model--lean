module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Fourier
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit constants for contour errors and the final Fejér mean -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Real (exp)

def width (N : ℝ) := (N^122)⁻¹
def seamCost (N : ℝ) := exp (-(N^21))
def shiftCost (N : ℝ) := exp (-(N^20))
def tailCost (N : ℝ) := exp (-(2*N^18))
def size (N : ℝ) := exp (N^18/16)
def countMean (N : ℝ) := ⌈exp (N^18)⌉₊
def delta (N : ℝ) := exp (-(N^18/2))

variable {N : ℝ}

theorem countMean_pos (N : ℝ) : 0 < countMean N := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem decay_order (hN : 2000 ≤ N) {i j : ℕ} (h : i < j) :
    2000 * N^i ≤ N^j := by
  have h₀ : 1 ≤ N := by linarith only [hN]
  exact (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ N^i)).trans
    ((pow_succ' N i).ge.trans (pow_le_pow_right₀ h₀ h))

theorem norm_cost (hN : 2000 ≤ N) :
    size N + (band N).card * ((2*size N) * N^2) ≤ exp (N^18 / 4) := by
  have h : 1 ≤ N := by linarith only [hN]
  have hs : 1 + ((band N).card : ℝ) * 2 * N^2 ≤ exp (N^18 / 16) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right (card N) (sq_nonneg N),
      decay_order hN (by decide : 4 < 18), pow_le_pow_right₀ h (by decide : 2 ≤ 4),
      show 0 ≤ N^4 by positivity]
  calc
    _ = (1 + ((band N).card : ℝ) * 2 * N^2) * size N := by ring
    _ ≤ exp (N^18/16) * exp (N^18/16) := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [show 0 ≤ N^18 by positivity]

theorem final_cost (hN : 2000 ≤ N) {D ε : ℝ} (hD : D ≤ exp (N^18/4))
    (he : ε ≤ shiftCost N) :
    D * delta N + ε + D * (4 / delta N) / countMean N + countMean N * tailCost N ≤
      exp (-(N^9)) := by
  let T := N^18
  let q := exp (-(T/4))
  have h : 1 ≤ N := by linarith only [hN]
  have hp : 0 ≤ T := pow_nonneg (by positivity) _
  have h₁ : D * delta N ≤ q := by
    refine (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    unfold q T
    congr 1
    ring
  have h₂ : ε ≤ q := by
    refine he.trans (Real.exp_le_exp.mpr ?_)
    unfold T
    linarith only [pow_le_pow_right₀ h (by decide : 18 ≤ 20), show 0 ≤ N^18 by positivity]
  have hm : exp T ≤ (countMean N : ℝ) := Nat.le_ceil _
  have h₃ : D * (4 / delta N) / countMean N ≤ 4 * q := by
    refine (div_le_div₀ (show 0 ≤ exp (N^18/4) * (4 / delta N) by unfold delta; positivity)
      (mul_le_mul_of_nonneg_right hD (by unfold delta; positivity))
        (Real.exp_pos T) hm).trans_eq ?_
    rw [delta, ← mul_div_assoc, mul_comm _ 4, mul_div_assoc, mul_div_assoc, ← Real.exp_sub,
      ← Real.exp_sub]
    unfold q T
    congr 2
    ring
  have h₄ : countMean N * tailCost N ≤ 2 * q := by
    have hm' : (countMean N : ℝ) ≤ 2 * exp T := by
      have ha : (countMean N : ℝ) < exp T + 1 := Nat.ceil_lt_add_one (Real.exp_pos T).le
      linarith only [ha, Real.one_le_exp_iff.mpr hp]
    refine (mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show T + -(2*N^18) ≤ -(T/4) by change T + -(2*T) ≤ -(T/4); linarith)) zero_le_two
  have h₅ : 8 * q ≤ exp (-(N^9)) := by
    refine (mul_le_mul_of_nonneg_right (show 8 ≤ exp 8 by linarith only [Real.add_one_le_exp 8])
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    unfold T
    linarith only [decay_order hN (by decide : 9 < 18), one_le_pow₀ (n := 9) h]
  linarith only [h₁, h₂, h₃, h₄, h₅]

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
