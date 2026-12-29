module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Extend
import Mathlib.Tactic.Ring

/-! # Normalization of the displaced test after adding outer transfer steps -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Frequency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Each term of the two-step displaced test has the same total transfer length. -/
theorem displaced_smul_square (A X Y : E →L[ℂ] E) (c : ℂ) (odd : Bool) (m L : ℕ)
    (hL : 100*m ≤ L) :
    displaced ((c • A)^2) X Y odd m L = c^(4*L) • displaced (A^2) X Y odd m L := by
  rw [displaced_square (c • A), displaced_square A, smul_sub, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjL := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hL
    have he : 2*L+(2*j+(2*L-2*j)) = 4*L := by omega
    have hterm : (c • A)^(2*L-2*j) * X * (c • A)^(2*j) * Y * (c • A)^(2*L) =
        c^(4*L) • (A^(2*L-2*j) * X * A^(2*j) * Y * A^(2*L)) := by
      simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, he]
    rw [hterm, smul_comm]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjL := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hL
    have he : (2*L-2*j)+(2*j+2*L) = 4*L := by omega
    have hterm : (c • A)^(2*L) * Y * (c • A)^(2*j) * X * (c • A)^(2*L-2*j) =
        c^(4*L) • (A^(2*L) * Y * A^(2*j) * X * A^(2*L-2*j)) := by
      simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, he]
    rw [hterm, smul_comm]

/-- The bound with one right transfer step gives a normalized bound one interval later. -/
theorem normalized_displaced (A X Y : E →L[ℂ] E) (a : ℝ) (ha : 0 < a) (hA : ‖A‖ ≤ a)
    (odd : Bool) (m L : ℕ) (hL : 100*m < L) {ε : ℝ}
    (h : ‖displaced (A^2) X Y odd m L * A‖ ≤ a^(4*L+1)*ε) :
    ‖displaced ((((a⁻¹ : ℝ) : ℂ) • A)^2) X Y odd m (L+1)‖ ≤ ε := by
  let F := displaced (A^2) X Y odd m L
  have hA₂ : ‖A^2‖ ≤ a^2 := by
    rw [pow_two, pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul hA hA (norm_nonneg _) ha.le)
  have he : A^2 * F * A^2 = A^2 * (F * A) * A := by simp only [pow_two, mul_assoc]
  have hraw : ‖displaced (A^2) X Y odd m (L+1)‖ ≤ a^(4*(L+1))*ε := by
    rw [displaced_add (A^2) X Y odd m L hL.le 1, pow_one]
    change ‖A^2 * F * A^2‖ ≤ _
    rw [he]
    calc
      _ ≤ (‖A^2‖ * ‖F*A‖) * ‖A‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (a^2 * ‖F*A‖) * a :=
        mul_le_mul (mul_le_mul_of_nonneg_right hA₂ (norm_nonneg _)) hA
          (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      _ ≤ (a^2 * (a^(4*L+1)*ε))*a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) ha.le
      _ = (a^2 * a^(4*L+1) * a^1)*ε := by rw [pow_one]; ring
      _ = _ := by rw [← pow_add, ← pow_add, show 2+(4*L+1)+1 = 4*(L+1) by omega]
  rw [displaced_smul_square A X Y _ odd m (L+1) (by omega), norm_smul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_pow]
  refine (mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr (pow_nonneg ha.le _))).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

/-- The same normalized bound holds after adding more outer transfer steps. -/
theorem normalized_displaced_mono (A X Y : E →L[ℂ] E) (a : ℝ) (ha : 0 < a) (hA : ‖A‖ ≤ a)
    (odd : Bool) (m L : ℕ) (hL : 100*m < L) {ε : ℝ}
    (h : ‖displaced (A^2) X Y odd m L * A‖ ≤ a^(4*L+1)*ε) {L' : ℕ} (hLL' : L+1 ≤ L') :
    ‖displaced ((((a⁻¹ : ℝ) : ℂ) • A)^2) X Y odd m L'‖ ≤ ε := by
  let B := (((a⁻¹ : ℝ) : ℂ) • A)
  have hB : ‖B‖ ≤ 1 := by
    change ‖((a⁻¹ : ℝ) : ℂ) • A‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')
  exact (displaced_mono (B^2) X Y odd m (L+1) (Energy.contract_pow hB 2) (by omega) hLL').trans
    (normalized_displaced A X Y a ha hA odd m L hL h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
