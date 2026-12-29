module

public import Mathlib.Analysis.Complex.Liouville

/-! # Vanishing derivatives from a local power bound -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Metric Set
open scoped Topology

/-- Cauchy's estimate on circles shrinking to zero detects vanishing derivatives. -/
theorem iteratedDeriv_eq_zero_of_local_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} {n k : ℕ} (hk : k < n)
    (hbound : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ ≤ C * ‖z‖ ^ n) :
    iteratedDeriv k f 0 = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hbound
  have hlim : Tendsto (fun r : ℝ => ((k.factorial : ℝ) * C) * r ^ (n - k))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ => ((k.factorial : ℝ) * C) * r ^ (n - k))
        (0 : ℝ) := by fun_prop
    simpa only [zero_pow (Nat.sub_ne_zero_of_lt hk), mul_zero] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hsphere (z : ℂ) (hz : z ∈ sphere 0 r) : ‖f z‖ ≤ C * r ^ n := by
    have hnorm : ‖z‖ = r := by simpa only [mem_sphere_iff_norm, sub_zero] using hz
    have hz' : z ∈ ball (0 : ℂ) δ := by simpa [mem_ball, dist_zero_right, hnorm] using hr.2
    have hzbound : ‖f z‖ ≤ C * ‖z‖ ^ n := hball hz'
    simpa only [hnorm] using hzbound
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr.1
    hf.diffContOnCl hsphere).trans_eq ?_
  have hp : r ^ n = r ^ k * r ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk.le]
  rw [hp]
  apply (div_eq_iff (pow_ne_zero _ (ne_of_gt hr.1))).2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
