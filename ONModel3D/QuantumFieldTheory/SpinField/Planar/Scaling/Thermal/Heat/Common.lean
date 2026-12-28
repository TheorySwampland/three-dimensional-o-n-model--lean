module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Jet

/-! The constant left by integrating a local gradient is fixed by
the same short-distance polynomial on both magnetic columns. Its vacuum
term survives in each column and cancels in their difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Set Finset

/-- Simultaneous extrapolation of the unmarked column `U` and the column
`A` with the normalized outer word. Both have the same critical term `Z`.
The coefficients include the scale factors for each contracted word. -/
structure Common (m : ℕ) (α : Fin m → ℝ) (U A : Fin m → ℝ → ℝ)
    (D E Z : ℝ) : Prop where
  lower : 2 ≤ D * |Z|
  size : ∑ j, |α j * U j 1| ≤ D
  unmarked : |(∑ j, α j * U j 1) - Z| ≤ E / 2
  marked : |(∑ j, α j * A j 1) - Z| ≤ E / 2

namespace Common

variable {m : ℕ} {α : Fin m → ℝ} {U A : Fin m → ℝ → ℝ} {D E Z : ℝ}

/-- The lower bound on the critical shape is used only after the
common extrapolation. The individual signed terms need not be positive. -/
theorem mass (h : Common m α U A D E Z) (hD : 0 ≤ D) (hsmall : D * E ≤ 1) :
    1 ≤ D * |∑ j, α j * U j 1| := by
  have he := abs_sub_abs_le_abs_sub Z (∑ j, α j * U j 1)
  rw [abs_sub_comm Z] at he
  linarith only [h.lower, hsmall, mul_le_mul_of_nonneg_left (he.trans h.unmarked) hD]

theorem cancel (h : Common m α U A D E Z) :
    |∑ j, α j * (A j - U j) 1| ≤ E := by
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
  have hb := abs_sub_le (∑ j, α j * A j 1) Z (∑ j, α j * U j 1)
  rw [abs_sub_comm Z] at hb
  exact hb.trans ((add_le_add h.marked h.unmarked).trans_eq (add_halves E))

/-- Use the same scales with and without the external word, both in
the derivative replacement and in the operator fixing the constant. -/
theorem eliminate {k : ℕ} {q L : ℝ} (h : Common m α U A D E Z)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hsmall : D * E ≤ 1)
    (hstart : ∀ j, (A j 0 - U j 0) / U j 0 = q)
    (hl : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ D * U j x ^ 2)
    (hj : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, ∃ u a c X Y P R,
      HasDerivWithinAt (U j) u (Icc 0 1) x ∧ HasDerivWithinAt (A j) a (Icc 0 1) x ∧
      Jet k c X Y (U j x) (A j x) u a P R D L E) :
    Elimination m α U (fun j => A j - U j) q D (|L| + E) E :=
  ⟨hstart, fun j => Motion.of_jet hE (hl j) (hj j), h.mass hD hsmall, h.size, h.cancel⟩

end Common

/-- A quadratic bound can be charged to any larger positive cost,
without changing the signed test. -/
theorem Quadratic.enlarge {y w L Q D D' E : ℝ}
    (h : Quadratic y w L Q D E) (hD : D ≤ D') (hE : 0 ≤ E) :
    Quadratic y w L Q D' E :=
  ⟨h.positive, h.cost.trans (mul_le_mul_of_nonneg_right hD (add_nonneg (abs_nonneg _) hE))⟩

/-- A fixed finite-order test, before any estimate for the linear
coefficient. The initial weighted word may already have been expanded
out of a cluster of close points. -/
theorem transfer_of_common {m k : ℕ} {α : Fin m → ℝ} {U A : Fin m → ℝ → ℝ}
    {D E Z v y w L Q q : ℝ} (h : Common m α U A D E Z)
    (hq : Quadratic y w L Q D E) (hD : 0 ≤ D) (hE : 0 ≤ E) (hsmall : D * E ≤ 1)
    (hstart : ∀ j, (A j 0 - U j 0) / U j 0 = q)
    (hl : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ D * U j x ^ 2)
    (hj : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, ∃ u a c X Y P R,
      HasDerivWithinAt (U j) u (Icc 0 1) x ∧ HasDerivWithinAt (A j) a (Icc 0 1) x ∧
      Jet k c X Y (U j x) (A j x) u a P R D L E)
    (hv : |v| ≤ D * |q| + E) : Transfer v y w D E :=
  ⟨L, Q, hq, m, α, U, _, q, h.eliminate hD hE hsmall hstart hl hj, hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
