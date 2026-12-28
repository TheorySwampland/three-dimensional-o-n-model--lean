module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Variation

/-! Local continuity estimates for the moving radial measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

variable {f q : ℝ → ℝ} {T : ℝ} {a : ℕ}

theorem interval (hf : ∀ n, IntegrableOn f (band n)) (u v : ℝ) :
    IntervalIntegrable f volume u v := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max |u| |v|)
  have h₁ := abs_le.mp ((le_max_left _ _).trans hn)
  have h₂ := abs_le.mp ((le_max_right _ _).trans hn)
  exact intervalIntegrable_iff.mpr ((hf n).mono_set
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc h₁ h₂)))

/-- Radial speed in the units of the primitive. -/
def velocity (f : ℝ → ℝ) (s : ℝ) := Real.pi * f s

theorem velocity_interval (hf : ∀ n, IntegrableOn f (band n)) (u v : ℝ) :
    IntervalIntegrable (velocity f) volume u v :=
  (interval hf u v).const_mul _

private theorem cost (hf : ∀ n, IntegrableOn f (band n))
    (hq : ∀ n, IntegrableOn q (band n)) (a : ℕ) :
    IntegrableOn (fun s => velocity q s - velocity f s) (band a) ∧
      mass a (fun s => velocity q s - velocity f s) =
        Real.pi * mass a (fun s => q s - f s) := by
  have hi := ((hq a).const_mul Real.pi).sub ((hf a).const_mul Real.pi)
  refine ⟨hi, ?_⟩
  simp only [mass, velocity, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos, integral_const_mul]

theorem primitive_error (hf : ∀ n, IntegrableOn f (band n))
    (hq : ∀ n, IntegrableOn q (band n)) {s : ℝ} (hs : |s| ≤ a) :
    |(∫ u in (0 : ℝ)..s, velocity q u) - ∫ u in (0 : ℝ)..s, velocity f u| ≤
      Real.pi * mass a (fun u => q u - f u) := by
  rw [← intervalIntegral.integral_sub (velocity_interval hq _ _) (velocity_interval hf _ _),
    ← (cost hf hq a).2]
  exact segment_le hs (cost hf hq a).1 fun _ _ => le_rfl

theorem test_error (hf : ∀ n, IntegrableOn f (band n))
    (hq : ∀ n, IntegrableOn q (band n)) (n : ℕ) (hT : |T| ≤ a) :
    |tested (velocity q) T n - tested (velocity f) T n| ≤
      Real.pi * mass a (fun u => q u - f u) := by
  have hc := (cutoff_smooth T n).continuous
  unfold tested
  rw [← intervalIntegral.integral_sub ((velocity_interval hq _ _).continuousOn_mul hc.continuousOn)
    ((velocity_interval hf _ _).continuousOn_mul hc.continuousOn), ← (cost hf hq a).2]
  apply segment_le hT (cost hf hq a).1
  intro s _
  rw [← mul_sub, abs_mul, abs_of_nonneg (cutoff_range T n s).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_range T n s).2

theorem uniform_test {u w : ℝ → ℝ} {C : ℝ} (hu : Continuous u) (hw : Continuous w)
    (hT : 0 < T) (n : ℕ) (he : ∀ s ∈ Icc 0 T, |u s - w s| ≤ C) :
    |tested u T n - tested w T n| ≤ C * T := by
  have hc := (cutoff_smooth T n).continuous
  unfold tested
  rw [← intervalIntegral.integral_sub ((hu.intervalIntegrable _ _).continuousOn_mul hc.continuousOn)
    ((hw.intervalIntegrable _ _).continuousOn_mul hc.continuousOn), ← Real.norm_eq_abs]
  have hb (s : ℝ) (hs : s ∈ uIoc 0 T) :
      ‖cutoff T n s * u s - cutoff T n s * w s‖ ≤ C := by
    rw [uIoc_of_le hT.le] at hs
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (cutoff_range T n s).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_range T n s).2).trans
      (he s (Ioc_subset_Icc_self hs))
  simpa only [sub_zero, abs_of_pos hT] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
