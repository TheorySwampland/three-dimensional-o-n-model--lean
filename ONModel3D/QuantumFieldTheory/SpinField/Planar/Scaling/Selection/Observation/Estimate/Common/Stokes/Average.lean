module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Color

/-! At a lattice center each external window is a finite signed
spin average. The sum of the absolute coefficients is uniformly
bounded even when the physical window shrinks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Stress Stress.Fixed Stress.Fixed.Construction MeasureTheory QFTInfra.Foundation
open Response (mesh mesh_val)
open Equator.Trace.Source.Local.Report
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {n : ℕ} {h : ℝ} {x : Point 2}

def windowBox (n : ℕ) (h : ℝ) := box ⌈8 * ((n:ℝ)*h)⌉₊

def kernel (n : ℕ) (h : ℝ) (v : Site) :=
  (mesh n).val ^ 3 * Response.Probe.profile (mesh n) h (position (mesh n) v)

private theorem profile_eval (b : Spacing) (h : ℝ) (x : Point 2) :
    Response.Probe.profile b h x =
      ∫ t in Response.Cell.cube, Response.Probe.bump h (x + b.val • t) := rfl

private theorem profile_nonzero (b : Spacing) (hh : 0 < h)
    (hx : Response.Probe.profile b h x ≠ 0) :
    ‖x‖ ≤ 7*h + b.val := by
  by_contra ht
  apply hx
  rw [profile_eval]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem Response.Cell.compact_cube.measurableSet] with y hy
  change Response.Probe.bump h (x + b.val • y) = 0
  by_contra he
  have hu := Response.Probe.support_bump h (subset_tsupport _ he)
  rw [Metric.mem_closedBall,dist_zero_right,abs_of_pos hh] at hu
  have hv := Response.Cell.displacement hy b.val
  rw [abs_of_pos b.property] at hv
  have ha := norm_sub_le (x + b.val • y) (b.val • y)
  rw [add_sub_cancel_right] at ha
  exact ht (ha.trans (add_le_add hu hv))

theorem window_norm (hℓ : 1 ≤ (n:ℝ)*h) {v : Site} (hv : v ∈ windowBox n h) :
    ‖v‖ ≤ 9*((n:ℝ)*h) := by
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 8*((n:ℝ)*h) by linarith)
  exact (mem_box_norm.mp hv).trans (by linarith)

theorem kernel_zero (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h)
    {v : Site} (hv : v ∉ windowBox n h) : kernel n h v = 0 := by
  by_contra he
  have hm := profile_nonzero (mesh n) hh (right_ne_zero_of_mul he)
  have hx : ‖position (mesh n) v‖ = (mesh n).val * ‖v‖ := norm_sample_site (mesh n) v
  rw [hx,mesh_val hn,inv_mul_le_iff₀ (by positivity),mul_add,mul_inv_cancel₀
    (show (n:ℝ) ≠ 0 by positivity)] at hm
  exact hv (mem_box_norm.mpr (le_trans (by linarith : ‖v‖ ≤ 8*((n:ℝ)*h)) (Nat.le_ceil _)))

private theorem profile_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Spacing, ∀ h : ℝ, 0 < h → ∀ x : Point 2,
      |Response.Probe.profile b h x| ≤ (h^3)⁻¹ * C := by
  obtain ⟨C,hC⟩ := Response.Smoothing.compact_kernel.exists_bound_of_continuous
    Response.Smoothing.smooth_kernel.continuous
  refine ⟨max C 1,by positivity,fun b h hh x => ?_⟩
  rw [profile_eval,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const Response.Cell.compact_cube.measure_lt_top
    (C := (h^3)⁻¹ * max C 1) ?_).trans_eq (by rw [Response.Cell.cube_mass,mul_one])
  intro y _
  change ‖(h^3)⁻¹ * Response.Smoothing.kernel (h⁻¹ • (x + b.val • y))‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (h^3)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left ..)) (by positivity)

theorem kernel_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ h : ℝ, 0 < h → 1 ≤ (n:ℝ)*h →
      ∑ v ∈ windowBox n h, |kernel n h v| ≤ C := by
  obtain ⟨C,hC,hp⟩ := profile_bound
  refine ⟨19^3 * C,by positivity,fun n hn h hh hℓ => ?_⟩
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 8*((n:ℝ)*h) by positivity)
  have hc : ((windowBox n h).card : ℝ) ≤ (19 * ((n:ℝ)*h))^3 := by
    rw [windowBox,box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (Finset.sum_le_sum (s := windowBox n h) (fun v _ => show
    |kernel n h v| ≤ (mesh n).val ^ 3 * ((h^3)⁻¹ * C) from ?_)).trans ?_
  · rw [kernel,abs_mul,abs_of_pos (pow_pos (mesh n).property 3)]
    exact mul_le_mul_of_nonneg_left (hp _ _ hh _) (pow_nonneg (mesh n).property.le _)
  rw [Finset.sum_const,nsmul_eq_mul,mesh_val hn]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)

theorem signal_eq (z : Spacing → Spacing) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 1 ≤ (n:ℝ)*h) (x : Site) (l : Fin 2) (σ : SpinConfiguration 2) :
    External.signal z (mesh n) h (Ward.Detector.point (mesh n) x) l σ =
      ∑ v ∈ windowBox n h, (kernel n h v * (z (mesh n)).val) * (σ (x+v)).val l := by
  let b := mesh n
  have he (v : Site) : position b (x+v) - Ward.Detector.point b x = position b v := by
    funext i
    simp only [position,Ward.Detector.point,Pi.sub_apply,Pi.add_apply,Int.cast_add]
    ring
  unfold External.signal Response.Probe.signal Response.Probe.sample
  rw [Function.comp_apply,← (Equiv.addLeft x).tsum_eq]
  have hm (v : Site) :
      b.val ^ 3 * (Response.Probe.profile b h (position b (x+v) - Ward.Detector.point b x) *
        ((z b).val * (External.color l σ (x+v)).val 0)) =
      (kernel n h v * (z b).val) * (σ (x+v)).val l := by
    rw [he,External.color_zero]
    unfold kernel b
    ring
  refine (tsum_congr hm).trans (tsum_eq_sum fun v hv => ?_)
  rw [kernel_zero hn hh hℓ hv,zero_mul,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
end
