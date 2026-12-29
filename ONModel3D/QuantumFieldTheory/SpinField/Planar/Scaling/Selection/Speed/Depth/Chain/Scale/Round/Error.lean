module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Time
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Asymptotics Filter
open Meet.Weight (actual)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {l : Filter ℕ} {w D : ℕ → ℝ}

/-- The time rounding error after taking a square root absorbs any fixed
power of the width of the restarted reading. -/
theorem round_error (hw : Meet.PositiveScale l w) (hc : Common l w D)
    {m : ℕ} (hm : 0 < m) (L N q : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    let ℓ := Real.log (width m)
    let T := Speed.time (Real.log (width L)) ℓ
    ∀ᶠ n in l, let k := actual w D n
      ∀ x ∈ Set.Icc (T n) (T (n+1)),
        let s := x - ℓ*k
        let u := Real.log (width (roundedRadius (Real.exp s)))
        C * (width (radius m N k) : ℝ)^q * Real.sqrt |s-u| ≤ w n := by
  intro ℓ T
  let A := 2 * C * (width N : ℝ)^q
  have hsmall : ∀ᶠ n in l, A * Real.exp (-(actual w D n : ℝ)) ≤ w n := by
    have h := (hc.error hw (show (0 : ℝ) < 1 from one_pos) 2).const_mul_left A
    simpa only [neg_mul, one_mul, pow_one] using WordJet.extra_power hw (n := 1) h
  have hb : 0 < (width m : ℝ) := Nat.cast_pos.mpr (width_pos m)
  filter_upwards [round_time hw hc hm L (2*(q : ℝ)*ℓ+2), hsmall] with n ht hn
  intro k x hx s u
  have hy : 2 ≤ Real.exp s := (ht x hx).1
  have he : Real.exp ((2*(q : ℝ)*ℓ+2)*k) / Real.exp s ≤ Real.exp (-(k : ℝ)) :=
    (ht x hx).2.1
  rw [← Real.exp_sub, Real.exp_le_exp] at he
  have hi : (Real.exp s)⁻¹ ≤ Real.exp (-(2*(q : ℝ)*ℓ+2)*k) := by
    rw [← Real.exp_neg, Real.exp_le_exp]
    linarith only [he, Nat.cast_nonneg (α := ℝ) k]
  have hlog : |s-u| ≤ 2 / Real.exp s := by
    rw [abs_sub_comm]
    simpa only [radius, Nat.cast_zero, mul_zero, add_zero, Real.log_exp]
      using round_log hy m 0
  have hsqrt : Real.sqrt |s-u| ≤ 2 * Real.exp (-((q : ℝ)*ℓ+1)*k) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      _ ≤ 2 / Real.exp s := hlog
      _ ≤ 2 * Real.exp (-(2*(q : ℝ)*ℓ+2)*k) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hi zero_le_two
      _ ≤ (2 * Real.exp (-((q : ℝ)*ℓ+1)*k))^2 := by
        rw [mul_pow, ← Real.exp_natCast_mul,
          show ((2 : ℕ) : ℝ) * (-((q : ℝ)*ℓ+1)*k) = -(2*(q : ℝ)*ℓ+2)*k by push_cast; ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
  have hwidth : (width (radius m N k) : ℝ)^q =
      (width N : ℝ)^q * Real.exp ((q : ℝ)*ℓ*k) := by
    rw [width_radius, Nat.cast_mul, Nat.cast_pow, mul_pow]
    congr 1
    rw [show (q : ℝ)*ℓ*k = (q : ℝ)*((k : ℝ)*Real.log (width m)) by dsimp only [ℓ]; ring,
      Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hb]
  rw [hwidth]
  refine (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hC (by positivity))).trans ?_
  calc
    _ = A * (Real.exp ((q : ℝ)*ℓ*k) * Real.exp (-((q : ℝ)*ℓ+1)*k)) := by
      dsimp only [A]
      ring
    _ = A * Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_add, show (q : ℝ)*ℓ*k + (-((q : ℝ)*ℓ+1)*k) = -(k : ℝ) by ring]
    _ ≤ _ := hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
