module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall.Imaginary
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Denominator.Sine
import Mathlib.Tactic

/-! Two consequences of the complex comparison in the real wall law.
The pair estimate uses only the vanishing of the original one-point
function at x. The change of a coordinate requires no centering. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall

open LeeYang (mean bias)
open Response (avg)

variable {I : Type*} [Fintype I] {N : ℕ+} {H : (I → Spin N) → ℝ}
  {a j : Fin N} {x y : I} {S : Finset I} {t : ℝ}

private theorem root {u b s v : ℝ} (h : u^2 ≤ 12 * (|b|+1)^2 * s * v) :
    u ≤ 4 * (|b|+1) * Real.sqrt (s*v) := by
  rw [mul_assoc (12 * _)] at h
  have hp := nonneg_of_mul_nonneg_right ((sq_nonneg u).trans h) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp,mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (12:ℝ) ≤ 4^2) (sq_nonneg _)) hp)

theorem change (hs : Signal.Bound a H) (haj : a ≠ j) (S : Finset I)
    (b : ℝ) (x : I) (k : Fin N) :
    |mean (add H j S b) (bias x k) - mean H (bias x k)| ≤
      4 * (|b|+1) * Real.sqrt (S.card * ∑ i ∈ S, mean H (fun σ => bias x a σ * bias i a σ)) := by
  rcases S.eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h,show add H j ∅ b = H by ext; simp [add],sub_self,abs_zero]
    positivity
  have h := root (hs j haj S y hy b 0 (by norm_num) x k)
  rwa [real_avg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h

theorem pair (hs : Signal.Bound a H) (hH : Continuous H) (haj : a ≠ j) (hy : y ∈ S)
    (b : ℝ) (hx : mean H (bias x a) = 0) (ht : 0 < t) (hu : t ≤ 1/4) :
    |mean (add H j S b) (fun σ => bias x a σ * bias y a σ)| ≤
      4 * (|b|+1) * Real.sqrt (S.card * ∑ i ∈ S, mean H (fun σ => bias x a σ * bias i a σ)) / t + t := by
  have hv : |t| ≤ 1/4 := by rwa [abs_of_pos ht]
  have ha := root (hs j haj S y hy b t hv x a)
  rw [hx,Complex.ofReal_zero,sub_zero] at ha
  have hb := (sine_le hH a j S b x y hv).trans ha
  have hc := Denominator.sine (add_continuous hH j S b) (hv.trans (by norm_num)) x y a
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne',← sq,← abs_of_pos ht,← abs_mul]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,
    (abs_le.mp hc).1,(abs_le.mp hc).2,sq_abs t]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall
