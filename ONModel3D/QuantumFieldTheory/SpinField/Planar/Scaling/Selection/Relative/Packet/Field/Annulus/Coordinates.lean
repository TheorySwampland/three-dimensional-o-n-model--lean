module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Choose a positive starting depth for each lattice width. A fixed integer power of that width pays for both the block volume and the lost geometric decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

theorem coordinates {b d R : ℝ} (hb : 2 < b) (hd : 0 < d) (hR : 0 < R) (hR' : R < 1) :
    ∃ (a : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧
      2 * ((n:ℝ)+1) / b^k < d ∧
      (b^k)^3 ≤ C * R^k * ((n:ℝ)+1)^a := by
  have hb' : 1 < b := by linarith
  have hb₀ : 0 < b := zero_lt_one.trans hb'
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/R) hb'
  have hs : 1 ≤ R * b^m := by rw [mul_comm]; exact ((div_lt_iff₀ hR).mp hm).le
  let D := 1/R + 2/d
  have hD : 1 ≤ D :=
    ((one_lt_div hR).mpr hR').le.trans (le_add_of_nonneg_right (by positivity))
  have hD' : 2/d < D := lt_add_of_pos_left _ (by positivity)
  refine ⟨3+m,(D*b)^(3+m),pow_nonneg (mul_nonneg (zero_le_one.trans hD) hb₀.le) _,fun n => ?_⟩
  have hn : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨j,hj,hu⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hD
    (show 1 ≤ (n:ℝ)+1 by simp)) hb'
  let k := j+1
  refine ⟨k,Nat.succ_pos _,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity : 0 < b^k),mul_comm d,← div_lt_iff₀ hd]
    rw [mul_div_right_comm]
    exact (mul_lt_mul_of_pos_right hD' hn).trans hu
  · have hv : b^k ≤ D*b*((n:ℝ)+1) := by
      rw [show D*b*((n:ℝ)+1) = D*((n:ℝ)+1)*b by ring]
      exact (pow_succ b j).trans_le (mul_le_mul_of_nonneg_right hj hb₀.le)
    calc
      _ ≤ (b^k)^3 * (R*b^m)^k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs)
      _ = (b^k)^(3+m) * R^k := by
        rw [mul_pow,← pow_mul b m k,Nat.mul_comm m k,pow_mul b k m,pow_add]
        ring
      _ ≤ (D*b*((n:ℝ)+1))^(3+m) * R^k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv _) (by positivity)
      _ = _ := by rw [mul_pow]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
