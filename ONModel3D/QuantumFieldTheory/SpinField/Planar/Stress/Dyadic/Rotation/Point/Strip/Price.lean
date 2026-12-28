module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Constants
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Mean

/-! # Absorption of the patch count and of the two height errors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Real (exp)

variable {N : ℝ}

theorem contour_cost (hN : 2000 ≤ N) :
    ∃ m : ℕ, 0 < m ∧ period ≤ m * width N ∧
      (m : ℝ) * (2 * (seamCost N * width N) + 2 * (seamCost N * (4*N^16))) ≤
        shiftCost N := by
  have h : 1 ≤ N := by linarith only [hN]
  have hp : 0 < N := one_pos.trans_le h
  let m := ⌈2 * N^122⌉₊
  have hm : (m : ℝ) ≤ 3 * N^122 := by
    have hu : (m : ℝ) < 2 * N^122 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hu, one_le_pow₀ (n := 122) h]
  refine ⟨m, Nat.ceil_pos.mpr (by positivity), ?_, ?_⟩
  · refine period_two.le.trans ?_
    rw [width, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hw : width N ≤ N^16 := (inv_le_one_of_one_le₀ (one_le_pow₀ h)).trans (one_le_pow₀ h)
  have hc : (30 : ℝ) * N^138 ≤ exp (30 + 138*N) := by
    have ht : N ≤ exp N := by linarith only [Real.add_one_le_exp N]
    rw [Real.exp_add, show (138:ℝ) = ((138:ℕ):ℝ) by norm_num, Real.exp_natCast_mul]
    exact mul_le_mul (by linarith only [Real.add_one_le_exp 30])
      (pow_le_pow_left₀ hp.le ht _) (by positivity) (Real.exp_pos _).le
  have hs : 0 ≤ seamCost N := (Real.exp_pos _).le
  have hw' : 0 ≤ width N := by unfold width; positivity
  calc
    _ ≤ 3*N^122 * (2*(seamCost N*N^16) + 2*(seamCost N*(4*N^16))) := by gcongr
    _ = (30 * N^138) * seamCost N := by ring
    _ ≤ exp (30 + 138*N) * seamCost N := mul_le_mul_of_nonneg_right hc hs
    _ ≤ _ := by
      rw [seamCost, shiftCost, ← Real.exp_add, Real.exp_le_exp]
      linarith only [decay_order hN (by decide : 20 < 21),
        le_self_pow₀ h (by decide : 20 ≠ 0), hN]

theorem low_cost (hN : 2000 ≤ N) {k : ℤ} (hk : k ∈ band N) :
    exp (4 * |(k : ℝ)| * N^16) * shiftCost N ≤ tailCost N := by
  have hp : |(k : ℝ)| ≤ N^2 :=
    (by exact_mod_cast (abs_le.mpr (Finset.mem_Icc.mp hk) : |k| ≤ ⌊N^2⌋) :
      |(k : ℝ)| ≤ (⌊N^2⌋ : ℝ)).trans (Int.floor_le _)
  rw [shiftCost, tailCost, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ N^16 by positivity),
    decay_order hN (by decide : 18 < 20), show 0 ≤ N^18 by positivity]

theorem high_cost (hN : 2000 ≤ N) {k : ℤ} (hk : k ∉ band N) :
    shiftCost N + exp (-(4 * |(k : ℝ)| * N^16)) * size N ≤ tailCost N := by
  have h : 1 ≤ N := by linarith only [hN]
  have ht : ⌊N^2⌋ < |k| :=
    lt_of_not_ge fun he => hk (Finset.mem_Icc.mpr (abs_le.mp he))
  have hp : N^2 < |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact Int.floor_lt.mp ht
  have h₁ : shiftCost N ≤ exp (-(3 * N^18)) := by
    rw [shiftCost, Real.exp_le_exp]
    linarith only [decay_order hN (by decide : 18 < 20), show 0 ≤ N^18 by positivity]
  have h₂ : exp (-(4 * |(k : ℝ)| * N^16)) * size N ≤ exp (-(3 * N^18)) := by
    rw [size, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hp.le (show 0 ≤ N^16 by positivity),
      show 0 ≤ N^18 by positivity]
  have h₃ : 2 ≤ exp (N^18) := by linarith only [one_le_pow₀ (n := 18) h, Real.add_one_le_exp (N^18)]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans_eq ?_
  rw [tailCost, ← Real.exp_add]
  congr 1
  ring

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
