module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Triangle

/-! Each monomial records just the three products of its source
variables. A prescribed negative short leg removes one factorial slot
and leaves the positive long source as a prefactor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable

variable {d : ℕ} {F : Data Bool} {x y u v : ℂ} {r t : ℝ} {s : ℂ}

theorem Strip.term_value (h : Strip d F) (hr : x * y = r) (ht : u * y = t) (hs : x * v = s)
    (j m n : ℕ) :
    monomial x y u v (j+m) n (j+n) m * F (row (j+m) n) (row (j+n) m) =
      power F r t s j m n := by
  rw [h.symmetric.real, power, ← hr, ← ht, ← hs]
  simp only [monomial, weight, entry, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_natCast, pow_add, mul_pow, div_eq_mul_inv, mul_inv]
  ac_rfl

private theorem pred_factorial (m : ℕ) :
    (m.factorial : ℂ)⁻¹ = ((m+1).factorial : ℂ)⁻¹ * ((m+1 : ℕ) : ℂ) := by
  have hm : ((m+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hm, one_mul]

theorem Strip.term_derivative (h : Strip d F) (hr : x * y = r) (ht : u * y = t) (hs : x * v = s)
    (j m n : ℕ) :
    (if 1 ≤ m then monomial x y u v (j+m) n (j+n) (m-1) * F (row (j+m) n) (row (j+n) m)
      else 0) = x * slope F r t s j m n := by
  cases m with
  | zero => simp [slope]
  | succ m =>
    rw [ite_eq_left (show 1 ≤ m + 1 from Nat.succ_pos m), h.symmetric.real, slope, ← hr, ← ht, ← hs]
    simp only [monomial, weight, entry, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_natCast, Nat.succ_sub_one, pow_add, pow_one, mul_pow, div_eq_mul_inv, mul_inv]
    rw [pred_factorial m]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
