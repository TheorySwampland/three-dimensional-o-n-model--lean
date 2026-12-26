module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Cap
import Mathlib.Tactic.FieldSimp

/-! Control a polynomial after removing the double zero at the left
endpoint. Moving a maximizer a distance of order K⁻² suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Polynomial Set
local notation "U" => Icc (0:ℝ) 1

theorem cap_markov {P : ℝ[X]} {K : ℕ} {B : ℝ} (hP : P.natDegree ≤ K+K)
    (he : ∀ z ∈ U, |z^2 * P.eval z| ≤ B) {z : ℝ} (hz : z ∈ U) :
    |P.eval z| ≤ 2048 * (1+(K:ℝ)) ^ 4 * B := by
  obtain ⟨u,hu,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) P.continuous.abs.continuousOn
  have hb := (abs_nonneg _).trans (he u hu)
  refine (hm hz).trans ?_
  dsimp only
  rcases (abs_nonneg (P.eval u)).eq_or_lt with h | h
  · rw [← h]
    positivity
  let w := 1 / (32 * (1+(K:ℝ)) ^ 2)
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1 := by
    unfold w
    rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  let v := max u w
  have hv : v ∈ U := ⟨hu.1.trans (le_max_left _ _), max_le hu.2 hw'⟩
  have hd : |v-u| ≤ w := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left u w)), sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_left hw.le) (le_add_of_nonneg_right hu.1)
  have hs : Slope.Regular (fun t => P.eval t) (fun t => P.derivative.eval t) :=
    ⟨fun t _ => (P.derivative.hasDerivAt t).continuousAt.continuousWithinAt,
      fun t _ => (P.hasDerivAt t).hasDerivWithinAt⟩
  have hc := hs.diff_le (fun t ht => Slope.markov hP h (fun _ hy => hm hy) ht) hu hv
  have h₁ : 4 * ((K+K:ℕ):ℝ) ^ 2 * w ≤ 1/2 := by
    unfold w
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have h₂ : |P.eval u| / 2 ≤ |P.eval v| := by
    have hx := hc.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    linarith only [hx, mul_le_mul_of_nonneg_right h₁ h.le, abs_sub_abs_le_abs_sub (P.eval u) (P.eval v),
      abs_sub_comm (P.eval u) (P.eval v)]
  have h₃ : w^2 * (|P.eval u| / 2) ≤ B := by
    refine (mul_le_mul (pow_le_pow_left₀ hw.le (le_max_right u w) 2) h₂ (by positivity)
      (sq_nonneg v)).trans ?_
    simpa only [abs_mul, abs_of_nonneg (sq_nonneg v)] using he v hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2048 * (1+(K:ℝ))^4))
  unfold w
  field_simp
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
