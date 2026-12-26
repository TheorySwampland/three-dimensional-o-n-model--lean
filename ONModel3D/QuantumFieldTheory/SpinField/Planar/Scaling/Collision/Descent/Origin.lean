module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Sign

/-! Extend the derivative inequality to the missing member of the pencil.
The short variable remains fixed throughout the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Polynomial Filter
open scoped Topology ComplexConjugate

variable {d : ℕ} {P : ℕ → ℝ[X]}

theorem line_zero (d : ℕ) (P : ℕ → ℝ[X]) : line d P 0 = P 0 := by
  rw [line, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _)),
    pow_zero, map_one, one_mul]
  intro j _ hj
  rw [zero_pow hj, map_zero, zero_mul]

theorem derivative_line (d : ℕ) (P : ℕ → ℝ[X]) (r : ℝ) :
    derivative (line d P r) = line d (fun j => derivative (P j)) r := by
  simp only [line, map_sum, derivative_C_mul]

theorem continuous_aeval_line (d : ℕ) (P : ℕ → ℝ[X]) (z : ℂ) :
    Continuous (fun r : ℝ => aeval z (line d P r)) := by
  simp only [line, map_sum, map_mul, aeval_C, Complex.coe_algebraMap]
  exact continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp (continuous_id.pow j)).mul continuous_const

theorem splits_origin
    (h : ∀ r : ℝ, r ≠ 0 → ∀ z : ℂ, 0 < z.im →
      (aeval z (derivative (line d P r)) * conj (aeval z (line d P r))).im ≤ 0) :
    (P 0).Splits := by
  apply splits_of_sign
  intro z hz
  have hc : Continuous (fun r : ℝ =>
      (aeval z (derivative (line d P r)) * conj (aeval z (line d P r))).im) := by
    simp only [derivative_line]
    exact Complex.continuous_im.comp
      ((continuous_aeval_line d (fun j => derivative (P j)) z).mul
        (Complex.continuous_conj.comp (continuous_aeval_line d P z)))
  rw [← line_zero d P]
  refine le_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact h r hr z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
