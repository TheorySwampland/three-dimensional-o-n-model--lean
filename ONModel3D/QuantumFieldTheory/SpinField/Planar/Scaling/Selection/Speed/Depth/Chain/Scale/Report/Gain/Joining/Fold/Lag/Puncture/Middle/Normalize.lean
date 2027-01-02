module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Average
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize a measured numerator against its own marginal density. The divisor is that of the original site before any change of radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {I : Type} [Fintype I] {k n : ℕ} {B X : ℝ}
    {q : I → ℝ} {d u v : I → Direction} {y : Direction}

theorem price (hB : 0 ≤ B) (hX : 2*(k+1:ℝ) ≤ X)
    (hy : testNorm k 1 y ≤ 2*B*X)
    {a b : Direction} (ha : coeff 0 a = 1) :
    testNorm k 1 (a⁻¹ * b * y) ≤
      B*X^2 * ((1+testNorm k 1 a)^k * testNorm k 1 b) := by
  have hx := (by positivity : 0 ≤ 2*(k+1:ℝ)).trans hX
  have hv := Screen.inverse_bound (show constantCoeff a = 1 by
    rw [← coeff_zero_eq_constantCoeff_apply,ha]) k
  have ht := apply_nonneg (testNorm k 1) a
  have hb := apply_nonneg (testNorm k 1) b
  refine (map_mul_le_mul ..).trans ((mul_le_mul
    ((map_mul_le_mul ..).trans (mul_le_mul_of_nonneg_right hv hb))
    hy (apply_nonneg ..) (by positivity)).trans ?_)
  have hs := mul_le_mul_of_nonneg_right hX (by positivity :
    0 ≤ B*X*((1+testNorm k 1 a)^k*testNorm k 1 b))
  linarith only [hs]

set_option maxHeartbeats 1000000 in
theorem normalized (hB : 0 ≤ B) (hX : 2*(k+1:ℝ) ≤ X) (hn : 1 ≤ n)
    (hq : ∀ i, 0 ≤ q i)
    (hc : ∀ i, coeff 0 (d i) = 1)
    (hd : ∑ i, q i * (1+testNorm k 1 (d i))^(k*(2*n)) ≤ X)
    (hu : ∑ i, q i * testNorm k 1 (u i)^(2*n) ≤ X^(5*(2*n)+2))
    (hy : testNorm k 1 y ≤ 2*B*X)
    (hv : ∀ i, v i = (d i)⁻¹ * u i * y) :
    ∑ i, q i * testNorm k 1 (v i)^n ≤ (B*X^9)^n := by
  have hx : 1 ≤ X := by linarith only [hX,Nat.cast_nonneg (α := ℝ) k]
  have hm := zero_le_one.trans hx
  rw [show B*X^9 = B*X^2 * (X*X^6) by ring]
  refine paired (f := fun i => (1+testNorm k 1 (d i))^k)
    (g := fun i => testNorm k 1 (u i)) hq hm (by positivity) (by positivity) ?_ ?_ ?_
  · intro i
    rw [hv i]
    exact price hB hX hy (hc i)
  · simp only [← pow_mul]
    exact hd.trans (le_self_pow₀ hx (by omega))
  rw [← pow_mul]
  exact hu.trans (pow_le_pow_right₀ hx (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
