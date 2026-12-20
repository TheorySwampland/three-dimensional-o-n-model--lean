module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonSpace
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonFlux
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonRadial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! A harmonic remainder equals its average on every sphere centered at
the evaluation point. A sufficiently large sphere lies outside any
prescribed compact set, where the remainder is uniformly small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter MeasureTheory
open scoped Topology
open Newton (Space Sphere angular laplacian)

variable {u : Space → ℝ}

private theorem angular_of_harmonic (hu : ContDiff ℝ 2 u) (hh : ∀ x, laplacian u x = 0)
    (x : Space) {r : ℝ} (hr : 0 < r) :
    angular (fun z => u (z + x)) r = 4 * Real.pi * u x := by
  let v (z : Space) := u (z + x)
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_id.add contDiff_const)
  have hv₀ (z : Space) : laplacian v z = 0 := by
    have he (f : Space → ℝ) (i : Fin 3) :
        Newton.slope (fun y => f (y + x)) i = fun y => Newton.slope f i (y + x) := by
      funext y
      rw [Newton.slope,fderiv_comp_add_right]
      rfl
    simpa only [v,laplacian,Newton.divField,he] using hh (z + x)
  obtain ⟨c,hc,hder⟩ := exists_deriv_eq_slope (angular v) hr
    (Newton.continuous_angular hv.continuous).continuousOn
    (Newton.differentiable_angular hv).differentiableOn
  have hflux := (Newton.radial_flux hv hc.1).symm
  simp only [Newton.ballIntegral,hv₀,integral_zero] at hflux
  have hzero := (mul_eq_zero.mp hflux).resolve_left (pow_ne_zero 2 hc.1.ne')
  rw [hder,sub_zero] at hzero
  have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hr.ne')
  simpa only [v,zero_add] using he.trans (Newton.angular_zero v)

theorem eq_zero_of_harmonic_tendsto (hu : ContDiff ℝ 2 u) (hh : ∀ x, laplacian u x = 0)
    (ht : Tendsto u (cocompact Space) (𝓝 0)) : ∀ x, u x = 0 := by
  intro x
  by_contra hx
  have hx' := norm_pos_iff.mpr hx
  obtain ⟨K,hK,hsmall⟩ := mem_cocompact.mp (ht (Metric.ball_mem_nhds 0 (half_pos hx')))
  obtain ⟨r,hr,hsub⟩ := hK.isBounded.subset_ball_lt 0 x
  have hbound (ω : Sphere) : ‖u (r • (ω : Space) + x)‖ ≤ ‖u x‖ / 2 := by
    refine (mem_ball_zero_iff.mp (hsmall ?_)).le
    intro hz
    have hlt := Metric.mem_ball.mp (hsub hz)
    rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Newton.norm_coe,
      Real.norm_of_nonneg hr.le,mul_one] at hlt
    exact lt_irrefl _ hlt
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure Space).toSphere)
    (ae_of_all _ hbound)
  change ‖angular (fun z => u (z+x)) r‖ ≤ _ at h
  rw [angular_of_harmonic hu hh x hr,Newton.sphere_area,norm_mul,
    Real.norm_of_nonneg (by positivity),mul_comm (‖u x‖ / 2)] at h
  exact (not_le_of_gt (mul_lt_mul_of_pos_left (half_lt_self hx') (by positivity))) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
