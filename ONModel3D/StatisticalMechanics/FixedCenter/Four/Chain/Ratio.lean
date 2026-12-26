module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Definition

/-! Positivity and doubling hold before any increments are integrated out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

variable [Fintype V] [Fintype E]
  {k : Side E → ℝ} {c : Side E × Fin m → ℝ}

omit [Fintype E] in
theorem bias_zero : bias (0 : E → ℝ) = (0 : Bond E m → ℝ) := by
  funext a
  cases a <;> simp [bias, shift]

omit [Fintype E] in
theorem bias_mul (t : E → ℝ) (x : ℝ) :
    bias (fun e => x*t e) = fun a : Bond E m => x*bias t a := by
  funext a
  cases a <;> simp [bias, shift, mul_ite]

omit [Fintype E] in
theorem strength_nonneg (hk : 0 ≤ k) (hc : 0 ≤ c) : ∀ a, 0 ≤ strength k c a := by
  rintro (i | a)
  · exact hk i
  · exact hc a

theorem Z_zero (u v : E → V) (k : Side E → ℝ) (c : Side E × Fin m → ℝ) :
    Z u v k c 0 = XY.partition (χ u v) (strength k c) 1 := by
  rw [Z, bias_zero, Large.Plane.tablePartition_zero, Complex.ofReal_re]

theorem Z_le (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) :
    Z u v k c 0 ≤ Z u v k c t := by
  rw [Z_zero]
  exact Large.Plane.partition_le_table _ (strength_nonneg hk hc) _

theorem Z_pos (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) : 0 < Z u v k c t :=
  (show 0 < Z u v k c 0 by rw [Z_zero]; exact XY.partition_pos _ _ _).trans_le
    (Z_le u v hk hc t)

theorem one_le_ratio (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) : 1 ≤ ratio u v k c t :=
  (one_le_div (Z_pos u v hk hc 0)).mpr (Z_le u v hk hc t)

theorem ratio_double (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) :
    ratio u v k c t ^ 4 ≤ ratio u v k c (fun e => 2*t e) := by
  have hz := Z_pos u v hk hc 0
  have he : Z u v k c t ^ 4 ≤ Z u v k c 0 ^ 3 * Z u v k c (fun e => 2*t e) := by
    rw [Z_zero, Z, Z, bias_mul]
    exact Large.Plane.tablePartition_double _ (strength_nonneg hk hc) _
  rw [ratio, ratio, div_pow, div_le_div_iff₀ (pow_pos hz 4) hz]
  exact (mul_le_mul_of_nonneg_right he hz.le).trans_eq (by ring)

theorem gain_double (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) :
    4 * gain u v k c t ≤ gain u v k c (fun e => 2*t e) := by
  have ht := div_pos (Z_pos u v hk hc t) (Z_pos u v hk hc 0)
  have h := Real.log_le_log (pow_pos ht 4) (ratio_double u v hk hc t)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
