module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Setup

/-! Each translated box lies in the remote annulus. Translating its
two sites together preserves the diameter bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open Triple
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {i j k : ℕ} {x t y s : Site}

theorem card (i : ℕ) : ((region i).card : ℝ) ≤ 343 * vol i := by
  rw [region,box_card,vol,show (343:ℝ) = 7^3 by norm_num,← mul_pow]
  have h : 0 < (2:ℕ)^i := by positivity
  exact_mod_cast Nat.pow_le_pow_left (show 2 * (5 * 2^i / 2) + 1 ≤ 7 * 2^i by omega) 3

theorem inside (hx : x ∈ region i) : ‖x‖ ≤ 3 * (2:ℝ)^i := by
  refine (Critical.mem_box_norm.mp hx).trans ?_
  exact_mod_cast (show 5 * 2^i / 2 ≤ 3 * 2^i by omega)

private theorem remote_sub (hs : Span j s) (hx : ‖x‖ ≤ (2:ℝ)^j) : Remote j (x-s) := by
  rw [Remote,norm_sub_rev]
  constructor
  · exact le_trans (by linarith only [hx,hs.1]) (norm_sub_norm_le s x)
  · exact (norm_sub_le s x).trans (by linarith only [hx,hs.2,norm_nonneg x])

theorem remote (hkj : k + 8 ≤ j) (hs : Span j s) (hx : x ∈ region k) :
    Remote j (x+s) := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hkj
  rw [pow_add] at h
  rw [← sub_neg_eq_add]
  apply remote_sub (by simpa [Span] using hs)
  linarith only [h,inside hx,norm_nonneg x]

theorem close (hx : x ∈ region k) (ht : t ∈ region k) :
    ‖(x+s)-(t+s)‖ ≤ (2:ℝ)^(k+3) := by
  rw [add_sub_add_right_eq_sub,pow_add]
  exact (norm_sub_le x t).trans (by linarith only [inside hx,inside ht,norm_nonneg x])

theorem away (hij : i + 8 ≤ j) (hs : Span j s) (hy : y ∈ box (2^i)) :
    Remote j (y-s) := by
  apply remote_sub hs
  simpa using (Critical.mem_box_norm.mp hy).trans
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
