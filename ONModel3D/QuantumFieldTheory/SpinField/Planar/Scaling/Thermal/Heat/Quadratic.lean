module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Elimination
public import Mathlib.Algebra.QuadraticDiscriminant

/-! Double-angle positivity, `heated/local.md` (5)–(6). The two copies
give a real quadratic polynomial. Its constant term is a single heat
reading, while its quadratic coefficient can involve more magnetic legs
than the word being estimated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

/-- One fixed signed window. The quadratic coefficient is paid by
another local magnetic word `w` and the error from very close pairs. -/
structure Quadratic (y w L Q D E : ℝ) : Prop where
  positive : ∀ u : ℝ, 0 ≤ 2 * y + 4 * u * L + u ^ 2 * Q
  cost : Q ≤ D * (|w| + E)

namespace Quadratic

variable {y w L Q D E A B S s δ : ℝ}

/-- The discriminant estimate includes the degenerate case `Q = 0`. -/
theorem discriminant (h : Quadratic y w L Q D E) :
    L ^ 2 ≤ |y| * (D * (|w| + E)) := by
  have h₀ : 0 ≤ y := by simpa using h.positive 0
  have hq := discrim_le_zero (a := Q) (b := 4 * L) (c := 2 * y) (fun u => by
    convert h.positive u using 1
    ring)
  unfold discrim at hq
  rw [abs_of_nonneg h₀]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.cost h₀)
  nlinarith [sq_nonneg L]

/-- When both inputs have a loss `δ`, the extra cost of the signed window
gives a loss of `3δ/2` in the arithmetic mean of the exponents. -/
theorem linear (h : Quadratic y w L Q (S ^ δ) (S ^ (-(10 : ℝ))))
    (hS : 1 ≤ S) (hs : s ≤ 3) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hy : |y| ≤ A * S ^ (-3 + δ)) (hw : |w| ≤ B * S ^ (-s + δ)) :
    |L| ≤ (A * (B+1) + 1) * S ^ (-(3+s)/2 + 3*δ/2) := by
  have hp := zero_lt_one.trans_le hS
  have he : S ^ (-(10 : ℝ)) ≤ S ^ (-s + δ) :=
    Real.rpow_le_rpow_of_exponent_le hS (by linarith)
  have hw' := add_le_add hw he
  rw [← add_one_mul] at hw'
  refine (sq_le_sq₀ (abs_nonneg L) (by positivity)).mp ?_
  rw [sq_abs]
  refine h.discriminant.trans ?_
  calc
    _ ≤ A * S ^ (-3 + δ) * (S ^ δ * ((B+1) * S ^ (-s + δ))) := by gcongr
    _ = A * (B+1) * (S ^ (-(3+s)/2 + 3*δ/2)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hp.le]
      push_cast
      rw [show (-(3+s)/2 + 3*δ/2) * 2 = (-3 + δ) + (δ + (-s + δ)) by ring,
        Real.rpow_add hp (-3 + δ), Real.rpow_add hp δ]
      ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A * (B+1))]) (sq_nonneg _)

end Quadratic

/-- The fixed-order transfer for one weighted magnetic response `v`.
The signed heat test controls the moving derivative before the endpoint
polynomial is applied, and `E` covers the short-distance remainders. -/
def Transfer (v y w D E : ℝ) : Prop :=
  ∃ L Q, Quadratic y w L Q D E ∧ ∃ m a U V q,
    Elimination m a U V q D (|L| + E) E ∧ |v| ≤ D * |q| + E

/-- Combining the discriminant with the common endpoint elimination. -/
theorem Transfer.bound {v y w A B S s δ : ℝ}
    (h : Transfer v y w (S ^ δ) (S ^ (-(10 : ℝ))))
    (hS : 1 ≤ S) (hs : s ≤ 3) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hy : |y| ≤ A * S ^ (-3 + δ)) (hw : |w| ≤ B * S ^ (-s + δ)) :
    |v| ≤ 3 * (A * (B+1) + 1 + 1) * S ^ (-(3+s)/2 + 13*δ/2) := by
  obtain ⟨L, Q, hq, m, a, U, V, q, hel, hv⟩ := h
  have hp := zero_lt_one.trans_le hS
  have hl := hq.linear hS hs hδ hA hB hy hw
  have he : S ^ (-(10 : ℝ)) ≤ S ^ (-(3+s)/2 + 3*δ/2) :=
    Real.rpow_le_rpow_of_exponent_le hS (by linarith)
  have hh := add_le_add hl he
  rw [← add_one_mul] at hh
  refine (hel.local_bound (Real.one_le_rpow hS hδ.le)
    (le_add_of_nonneg_left (abs_nonneg L)) (by positivity) hv).trans
      ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
  rw [show -(3+s)/2 + 13*δ/2 = δ * (↑(5 : ℕ) : ℝ) + (-(3+s)/2 + 3*δ/2) by
    push_cast; ring, Real.rpow_add hp (δ * ↑(5 : ℕ)), Real.rpow_mul_natCast hp.le]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
