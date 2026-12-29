module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single exponentially growing cutoff preserves exponential decay of the annular error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Real

private theorem polynomial_exp (j : ℕ) {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    (1 + x) ^ j * exp (-(2 * b * x)) ≤
      ((j.factorial : ℝ) / b ^ j * exp b) * exp (-(b * x)) := by
  have h := pow_div_factorial_le_exp (b * (1 + x)) (by positivity) j
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  have hbound : (1 + x) ^ j ≤ (j.factorial : ℝ) / b ^ j * exp (b * (1 + x)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _)]
    simpa only [mul_comm ((1 + x) ^ j), mul_comm (j.factorial : ℝ)] using h
  refine (mul_le_mul_of_nonneg_right hbound (exp_nonneg _)).trans_eq ?_
  simp only [mul_assoc, ← exp_add]
  congr 1
  ring_nf

theorem clip_rate (k a : ℕ) (hk : 0 < k) {C c D r : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hr : 0 < r) :
    ∃ C' > (0 : ℝ), ∃ c' > (0 : ℝ), ∀ (m n : ℕ), 2 * m ≤ n →
      ∃ T > (0 : ℝ), T ^ k = exp (c * (n : ℝ) / 4) ∧
        ∀ {M E L u : ℝ}, 0 ≤ M → 0 ≤ E → 0 ≤ L → 0 ≤ u →
          M ≤ D * (1 + (n : ℝ)) ^ a →
          E ≤ D * exp (-(r * (n : ℝ))) →
          L ≤ D * (1 + (n : ℝ)) ^ a →
          u ≤ C * (1 + (n : ℝ)) ^ 2 * exp (-(c * ((n : ℝ) - (m : ℝ)))) →
          2 ^ (k + 1) * (2 ^ k * (M / T ^ k +
            (2 ^ (k - 1) * (E + L ^ k * u) + (2 * T) ^ k * u))) ≤
            C' * exp (-(c' * (n : ℝ))) := by
  let β := min (c / 4) r / 2
  let P := a * k + a + 2
  let B := (P.factorial : ℝ) / β ^ P * exp β
  let K : ℝ := 2 ^ (k + 1) *
    (2 ^ k * (D + (2 ^ (k - 1) * (D + D ^ k * C) + 2 ^ k * C)))
  have hβ : 0 < β := half_pos (lt_min (by positivity) hr)
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * B, mul_pos hK hB, β, hβ, fun m n hmn => ?_⟩
  let x := (n : ℝ)
  let T := exp (c * x / (4 * (k : ℝ)))
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hT : 0 < T := exp_pos _
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hTk : T ^ k = exp (c * x / 4) := by
    dsimp [T]
    rw [← exp_natCast_mul]
    congr 1
    field_simp
  refine ⟨T, hT, hTk, ?_⟩
  intro M E L u _ _ hL₀ hu₀ hM hE hL hu
  let Z := B * exp (-(β * x))
  have hβc : 2 * β ≤ c / 4 := by dsimp [β]; linarith only [min_le_left (c / 4) r]
  have hβr : 2 * β ≤ r := by dsimp [β]; linarith only [min_le_right (c / 4) r]
  have hβhalf : 2 * β ≤ c / 2 := hβc.trans (by linarith only [hc])
  have dominate {j : ℕ} {b : ℝ} (hj : j ≤ P) (hb : 2 * β ≤ b) :
      (1 + x) ^ j * exp (-(b * x)) ≤ Z := by
    have hw : (1 + x) ^ j ≤ (1 + x) ^ P :=
      pow_le_pow_right₀ (le_add_of_nonneg_right hx) hj
    have he : exp (-(b * x)) ≤ exp (-(2 * β * x)) :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb hx))
    exact (mul_le_mul hw he (exp_nonneg _) (pow_nonneg (by positivity) _)).trans
      (polynomial_exp P hβ hx)
  have hm : 2 * (m : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hmn
  have hu' : u ≤ C * (1 + x) ^ 2 * exp (-(c * x / 2)) := by
    have he : exp (-(c * (x - (m : ℝ)))) ≤ exp (-(c * x / 2)) := by
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hm hc.le]
    exact hu.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hM' : M / T ^ k ≤ D * Z := calc
    _ ≤ (D * (1 + x) ^ a) / T ^ k :=
      div_le_div_of_nonneg_right hM (pow_nonneg hT.le _)
    _ = D * ((1 + x) ^ a * exp (-(c / 4 * x))) := by
      rw [hTk, div_eq_mul_inv, ← exp_neg, show -(c * x / 4) = -(c / 4 * x) by ring_nf, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (dominate (by dsimp [P]; omega) hβc) hD.le
  have hE' : E ≤ D * Z :=
    hE.trans (mul_le_mul_of_nonneg_left
      (by simpa only [pow_zero, one_mul] using dominate (Nat.zero_le P) hβr) hD.le)
  have hL' : L ^ k * u ≤ (D ^ k * C) * Z := calc
    _ ≤ (D * (1 + x) ^ a) ^ k * (C * (1 + x) ^ 2 * exp (-(c * x / 2))) :=
      mul_le_mul (pow_le_pow_left₀ hL₀ hL k) hu' hu₀ (by positivity)
    _ = (D ^ k * C) * ((1 + x) ^ (a * k + 2) * exp (-(c / 2 * x))) := by
      rw [mul_pow, ← pow_mul, pow_add (1 + x) (a * k) 2,
        show -(c * x / 2) = -(c / 2 * x) by ring_nf]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (dominate (by dsimp [P]; omega) hβhalf) (by positivity)
  have hcut : (2 * T) ^ k * u ≤ (2 ^ k * C) * Z := calc
    _ ≤ (2 * T) ^ k * (C * (1 + x) ^ 2 * exp (-(c * x / 2))) :=
      mul_le_mul_of_nonneg_left hu' (by positivity)
    _ = (2 ^ k * C) * ((1 + x) ^ 2 * exp (-(c / 4 * x))) := by
      rw [mul_pow, hTk, show -(c / 4 * x) = c * x / 4 + -(c * x / 2) by ring_nf, exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (dominate (by dsimp [P]; omega) hβc) (by positivity)
  have hb := add_le_add hM'
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hE' hL') (by positivity : 0 ≤ (2 : ℝ) ^ (k - 1))) hcut)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2 : ℝ) ^ k))
    (by positivity : 0 ≤ (2 : ℝ) ^ (k + 1))).trans_eq ?_
  simp only [K, Z, x, mul_add, add_mul, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
