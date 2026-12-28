module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Bound

/-! A tested scale with index i ≤ j controls the curvature a fixed
number of octaves above j. The price is linear in the ratio of scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open NonGaussian Threshold

def dyadic (j : ℕ) : ℝ := standardCurvature (2 ^ j)

theorem dyadic_nonneg (j : ℕ) : 0 ≤ dyadic j := standard_nonneg _

theorem dyadic_step {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (k : ℕ) :
    ∃ b : ℕ, 4 ≤ b ∧ ∃ D : ℝ, 0 < D ∧ ∀ i j : ℕ, i ≤ j →
      (0 < i → k ≤ 2 ^ i →
        ((2 ^ i : ℕ) : ℝ) ^ 3 * pressure (c / ((2 ^ i : ℕ) : ℝ)) ≤ C) →
      dyadic (b+j) ≤ 1 / 2 * dyadic (b-3+j) + D * 2 ^ (j-i) := by
  obtain ⟨L, _, hL⟩ := contraction (A := 110592) (by norm_num) hc
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt L (by decide : (1:ℕ) < 2)
  let b := l+4
  have hb : 4 ≤ b := by unfold b; omega
  have hlb : L ≤ 2 ^ b := hl.le.trans (Nat.pow_le_pow_right (by decide) (by unfold b; omega))
  let P := 324 * C / c ^ 2 * 2 ^ b
  let Q := 81 / 2 * betaChi * (2 ^ b * (k+1:ℝ))
  have hp : 0 < P := by unfold P; positivity
  refine ⟨b, hb, max P Q, hp.trans_le (le_max_left ..), fun i j hij ht => ?_⟩
  let R : ℕ := 2 ^ (b+j)
  let s : ℕ := 2 ^ i
  have hR : 16 ≤ R := by
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 4 ≤ b + j by omega)
  have hs : 1 ≤ s := pow_pos (by decide : 0 < (2:ℕ)) i
  have hr : (R : ℝ) = 2 ^ b * (s : ℝ) * 2 ^ (j - i) := by
    unfold R s
    push_cast
    rw [pow_add, mul_assoc, ← pow_add (2:ℝ) i, Nat.add_sub_of_le hij]
  have hprev : R / 8 = 2 ^ (b-3+j) := by
    have he : R = 2 ^ (b-3+j) * 8 := by
      change 2 ^ (b+j) = 2 ^ (b-3+j) * (2:ℕ) ^ 3
      rw [← pow_add, show b-3+j+3=b+j by omega]
    rw [he, Nat.mul_div_cancel _ (by decide)]
  by_cases ht' : 0 < i ∧ k ≤ s
  · have hls : L * s ≤ R :=
      (Nat.mul_le_mul hlb (Nat.pow_le_pow_right (by decide) hij)).trans_eq (pow_add 2 b j).symm
    have hps := standard_price hR hs hc (ht ht'.1 ht'.2)
    rw [hprev] at hps
    refine hps.trans (add_le_add
      (mul_le_mul_of_nonneg_right (hL R s hs hls) (standard_nonneg _)) ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left P Q) (by positivity))
    have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
    change 324 * C / c ^ 2 * ((R : ℝ) / s) ≤ P * 2 ^ (j-i)
    rw [hr]
    unfold P
    apply le_of_eq
    field_simp
  · have hsk : s ≤ k + 1 := by
      by_cases hi : i = 0
      · simp [s,hi]
      · omega
    have hsk' : (s : ℝ) ≤ k + 1 := by exact_mod_cast hsk
    refine (standard_le_linear (show 1 ≤ R by omega)).trans ((le_add_of_nonneg_left
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) (dyadic_nonneg (b-3+j)))).trans' ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right P Q) (by positivity))
    rw [hr, ← mul_assoc]
    unfold Q
    have hβ := betaChi_pos
    gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
