module

public import ONModel3D.StatisticalMechanics.Susceptibility.Third.Triple

/-! The finite differential inequality of thermal.md (6). The charge
correction is exact along an arbitrary axial profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Third

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D t : ℝ} (A : Frame N V E D)

theorem variation (b : V → ℝ) (ht : 0 < t) (x y : V) :
    deriv (fun s : ℝ => A.defect (s • b) x y) t - 2 / t * A.defect (t • b) x y =
      ∑ z, b z * term A (t • b) x y z := by
  have hc := correction_sum A (t • b) x y
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hc
  rw [(defect_deriv A b x y t).deriv]
  simp only [term_eq, mul_add, Finset.sum_add_distrib]
  field_simp
  linarith only [hc]

theorem weighted {b : V → ℝ} (hb : ∀ z, 0 ≤ b z) (ht : 0 < t) (x y : V) :
    |deriv (fun s : ℝ => A.defect (s • b) x y) t - 2 / t * A.defect (t • b) x y| ≤
      2 * Real.sqrt (A.defect (t • b) x y) *
        ∑ z, b z * (Real.sqrt (A.defect (t • b) x z) * Real.sqrt (A.defect (t • b) z y)) := by
  rw [variation A b ht, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (hb z), mul_left_comm (2 * _)]
  exact mul_le_mul_of_nonneg_left (term_le A _ x y z) (hb z)

theorem bound (ht : 0 < t) (x y : V) :
    |deriv (fun s : ℝ => A.defect (fun _ => s) x y) t - 2 / t * A.defect (fun _ => t) x y| ≤
      2 * Real.sqrt (A.defect (fun _ => t) x y) *
        ∑ z, Real.sqrt (A.defect (fun _ => t) x z) * Real.sqrt (A.defect (fun _ => t) z y) := by
  have he (s : ℝ) : s • (1 : V → ℝ) = fun _ => s := funext fun _ => mul_one _
  simpa only [he, Pi.one_apply, one_mul] using weighted A (b := 1) (fun _ => zero_le_one) ht x y

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Third
end
