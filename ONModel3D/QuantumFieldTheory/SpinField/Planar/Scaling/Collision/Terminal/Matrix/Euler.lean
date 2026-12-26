module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Diagonalization of one Euler step and passage to the limit. If a
transition rate is zero the transfer is already exact for every positive
number of steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix

open Filter
open scoped Topology

variable {x y : ℝ}

theorem slope_pos (hx : 0 < x) (hy : 0 < y) : 0 < slope x y :=
  div_pos (Real.sqrt_pos.mpr (mul_pos hx hy)) hx

theorem decompose {r : ℝ} (hr : r ≠ 0) (v : ℝ × ℝ) :
    modes r (plusCoeff r v) (minusCoeff r v) = v := by
  apply Prod.ext <;> simp [modes, plusCoeff, minusCoeff] <;> field_simp <;> ring

private theorem step_modes {r m : ℝ} (hx : x * r = m) (hy : m * r = y)
    (h a b : ℝ) : step x y h (modes r a b) =
      modes r ((1 + m * h) * a) ((1 - m * h) * b) := by
  rw [← hy, ← hx]
  apply Prod.ext <;> simp [step, modes] <;> ring

theorem euler_eq (hx : 0 < x) (hy : 0 < y) (T : ℝ) (v : ℝ × ℝ) (n : ℕ) :
    euler x y T v n = modes (slope x y)
      ((1 + √(x*y) * T / n) ^ n * plusCoeff (slope x y) v)
      ((1 + (-(√(x*y) * T)) / n) ^ n * minusCoeff (slope x y) v) := by
  have hxr : x * slope x y = √(x*y) := mul_div_cancel₀ _ hx.ne'
  have hyr : √(x*y) * slope x y = y := by
    rw [slope, ← mul_div_assoc, ← sq, Real.sq_sqrt (mul_pos hx hy).le,
      mul_div_cancel_left₀ _ hx.ne']
  have hi (k : ℕ) : (step x y (T / n))^[k] v = modes (slope x y)
      ((1 + √(x*y) * T / n) ^ k * plusCoeff (slope x y) v)
      ((1 + (-(√(x*y) * T)) / n) ^ k * minusCoeff (slope x y) v) := by
    induction k with
    | zero =>
      rw [Function.iterate_zero_apply, pow_zero, pow_zero, one_mul, one_mul,
        decompose (slope_pos hx hy).ne']
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, step_modes hxr hyr, pow_succ, pow_succ]
      congr 1 <;> ring
  exact hi n

theorem tendsto_euler_explicit (hx : 0 < x) (hy : 0 < y) (T : ℝ) (v : ℝ × ℝ) :
    Tendsto (euler x y T v) atTop (𝓝 (modes (slope x y)
      (Real.exp (√(x*y) * T) * plusCoeff (slope x y) v)
      (Real.exp (-(√(x*y) * T)) * minusCoeff (slope x y) v))) := by
  have hp := (Real.tendsto_one_add_div_pow_exp (√(x*y) * T)).mul_const (plusCoeff (slope x y) v)
  have hn := (Real.tendsto_one_add_div_pow_exp (-(√(x*y) * T))).mul_const (minusCoeff (slope x y) v)
  exact ((hp.smul_const ((1, slope x y) : ℝ × ℝ)).add
    (hn.smul_const ((-1, slope x y) : ℝ × ℝ))).congr fun n => (euler_eq hx hy T v n).symm

theorem flow_eq (hx : 0 < x) (hy : 0 < y) (T : ℝ) (v : ℝ × ℝ) :
    flow x y T v = modes (slope x y)
      (Real.exp (√(x*y) * T) * plusCoeff (slope x y) v)
      (Real.exp (-(√(x*y) * T)) * minusCoeff (slope x y) v) :=
  (tendsto_euler_explicit hx hy T v).limUnder_eq

theorem euler_zero (h : x * y = 0) (T : ℝ) (v : ℝ × ℝ) {n : ℕ} (hn : n ≠ 0) :
    euler x y T v n = step x y T v := by
  have hi (k : ℕ) : (step x y (T / n))^[k] v = step x y (k * (T / n)) v := by
    induction k with
    | zero => simp [step]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rcases mul_eq_zero.mp h with rfl | rfl <;>
        apply Prod.ext <;> simp [step] <;> ring
  rw [euler, hi, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

theorem tendsto_euler_zero (h : x * y = 0) (T : ℝ) (v : ℝ × ℝ) :
    Tendsto (euler x y T v) atTop (𝓝 (step x y T v)) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ hn =>
    (euler_zero h T v hn.ne').symm)

/-- With either rate zero the transfer is linear in the total dose. -/
theorem flow_zero (h : x * y = 0) (T : ℝ) (v : ℝ × ℝ) :
    flow x y T v = step x y T v :=
  (tendsto_euler_zero h T v).limUnder_eq

theorem tendsto_euler (hx : 0 ≤ x) (hy : 0 ≤ y) (T : ℝ) (v : ℝ × ℝ) :
    Tendsto (euler x y T v) atTop (𝓝 (flow x y T v)) := by
  rcases (mul_nonneg hx hy).eq_or_lt with h | h
  · rw [flow_zero h.symm]
    exact tendsto_euler_zero h.symm T v
  · have h1 := pos_of_mul_pos_left h hy
    have h2 := pos_of_mul_pos_right h hx
    rw [flow_eq h1 h2]
    exact tendsto_euler_explicit h1 h2 T v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix
