module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Blur
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonFlux
import Mathlib.Tactic

/-! A smooth radial density of mass one. Outside its support its potential is the Newton
kernel, plateau/hit.md, (1), the lower half of the capacity formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space laplacian angular ballIntegral)
open Chain (newton cap source)
open scoped Topology

variable {r : ℝ} {x y z : Space}

theorem contDiff_cap_three (r : ℝ) : ContDiff ℝ 3 (cap r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

/-- The mass of the radial cutoff. -/
def mass (r : ℝ) : ℝ := ∫ x, cap r x

theorem compact_cap_zero (hr : 0 < r) : HasCompactSupport (cap r) := by
  have h := compact_cap hr 0
  simpa only [sub_zero] using h

theorem mass_pos (hr : 0 < r) : 0 < mass r := by
  refine (contDiff_cap_three r).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (compact_cap_zero hr) (Chain.cap_nonneg r) (x := 0) ?_
  rw [Chain.cap_one hr (by simpa using hr.le)]
  exact one_ne_zero

/-- A smooth radial density in the ball of radius `3 / 2 * r`. -/
def density (r : ℝ) (x : Space) : ℝ := (mass r)⁻¹ * cap r x

theorem contDiff_density (r : ℝ) : ContDiff ℝ 3 (density r) := contDiff_const.mul (contDiff_cap_three r)

theorem compact_density (hr : 0 < r) : HasCompactSupport (density r) := (compact_cap_zero hr).mul_left

theorem density_nonneg (hr : 0 < r) (x : Space) : 0 ≤ density r x :=
  mul_nonneg (inv_pos.mpr (mass_pos hr)).le (Chain.cap_nonneg r x)

theorem density_zero (hr : 0 < r) (hx : 3 / 2 * r ≤ ‖x‖) : density r x = 0 := by
  rw [density, Chain.cap_zero hr hx, mul_zero]

theorem density_even (r : ℝ) (x : Space) : density r (-x) = density r x := by
  rw [density, density, cap, cap, norm_neg]

theorem integral_density (hr : 0 < r) : ∫ x, density r x = 1 := by
  simp only [density]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (mass_pos hr).ne'

/-- The spherical means of a harmonic function. -/
theorem angular_harmonic {u : Space → ℝ} (hu : ContDiff ℝ 2 u) {s : ℝ}
    (h : ∀ x, ‖x‖ < s → laplacian u x = 0) {t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    angular u t = 4 * Real.pi * u 0 := by
  rw [← Newton.angular_zero]
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0]
  have hd := Newton.differentiable_angular hu
  have h1 : ∀ a ∈ Ioo 0 t, deriv (angular u) a = 0 := fun a ha => by
    have h2 := Newton.radial_flux hu ha.1
    have h3 : ballIntegral (laplacian u) a = 0 := by
      rw [ballIntegral]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => h x ?_
      exact (mem_ball_zero_iff.mp hx).trans (ha.2.trans_le hts)
    rw [h3] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero 2 ha.1.ne')
  obtain ⟨a, ha, hm⟩ := exists_deriv_eq_slope (angular u) h0 hd.continuous.continuousOn
    hd.differentiableOn
  rw [h1 a ha, eq_comm, div_eq_zero_iff] at hm
  rcases hm with hm | hm
  · linarith
  · linarith

/-- The mean of a harmonic function in the density. -/
theorem integral_density_harmonic (hr : 0 < r) {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (h : ∀ x, ‖x‖ < 3 / 2 * r → laplacian u x = 0) : ∫ x, density r x * u x = u 0 := by
  have hc := (contDiff_density r).continuous
  have i1 : Integrable fun x => density r x * u x :=
    (hc.mul hu.continuous).integrable_of_hasCompactSupport (compact_density hr).mul_right
  have i2 : Integrable (density r) := hc.integrable_of_hasCompactSupport (compact_density hr)
  have key : ∀ s ∈ Ioi (0:ℝ), s ^ 2 * angular (fun x => density r x * u x) s =
      s ^ 2 * angular (density r) s * u 0 := by
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    let c := (mass r)⁻¹ * Real.smoothTransition (2 - s ^ 2 / r ^ 2)
    have h1 (ω : Newton.Sphere) : density r (s • (ω : Space)) = c := by
      rw [density, cap, norm_smul, Newton.norm_coe, mul_one, Real.norm_eq_abs, sq_abs]
    have h2 : angular (fun x => density r x * u x) s = c * angular u s := by
      simp only [angular, h1, integral_const_mul]
    have h3 : angular (density r) s = c * (4 * Real.pi) := by
      simp only [angular, h1, integral_const, Newton.sphere_area, smul_eq_mul]
      ring
    rw [h2, h3]
    by_cases hsr : s < 3 / 2 * r
    · rw [angular_harmonic hu h hs0.le hsr.le]
      ring
    · obtain ⟨ω⟩ : Nonempty Newton.Sphere := ⟨⟨Newton.axis 0, by simp [Newton.axis]⟩⟩
      have h4 : c = 0 := by
        rw [← h1 ω]
        refine density_zero hr ?_
        rw [norm_smul, Newton.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
        exact not_lt.mp hsr
      rw [h4]
      ring
  rw [Newton.integral_polar _ i1, setIntegral_congr_fun measurableSet_Ioi key, integral_mul_const,
    ← Newton.integral_polar _ i2, integral_density hr, one_mul]

/-- The potential of the density is the Newton kernel outside its support. -/
theorem newton_density (hr : 0 < r) (hx : 3 / 2 * r < ‖x‖) : newton (density r) x = ‖x‖⁻¹ := by
  let e := (‖x‖ - 3 / 2 * r) / 3
  have he : 0 < e := by
    simp only [e]
    linarith
  have hw (w : Space) (h : ‖w‖ < 3 / 2 * r) : 3 / 2 * e < ‖w - x‖ := by
    have h1 := norm_sub_norm_le x w
    rw [norm_sub_rev x w] at h1
    simp only [e]
    linarith
  have hu : ContDiff ℝ 2 fun w : Space => source e (w - x) :=
    Chain.contDiff_shift (Chain.contDiff_source he) x
  have h1 := integral_density_harmonic hr hu fun w h => by
    rw [Chain.laplacian_translate]
    exact Chain.laplacian_source he (hw w h)
  have h2 : source e (0 - x) = ‖x‖⁻¹ := by
    rw [zero_sub, Chain.source_eq he (by
      have := hw 0 (by simpa using hr)
      rw [zero_sub] at this
      exact this.le), norm_neg]
  rw [h2] at h1
  rw [newton, ← h1]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  by_cases h : ‖w‖ < 3 / 2 * r
  · rw [Chain.source_eq he (hw w h).le, norm_sub_rev]
  · rw [density_zero hr (not_lt.mp h), zero_mul, zero_mul]

theorem contDiff_slope_density (r : ℝ) (i : Fin 3) : ContDiff ℝ 2 (Newton.slope (density r) i) :=
  ((contDiff_density r).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

theorem slope_density_odd (r : ℝ) (i : Fin 3) (z : Space) :
    Newton.slope (density r) i (-z) = -1 * Newton.slope (density r) i z := by
  have h1 : (fun x => density r (-x)) = density r := funext (density_even r)
  have h2 := ((contDiff_density r).differentiable three_ne_zero (-z)).hasFDerivAt.comp z
    (hasFDerivAt_id z).neg
  have h3 : fderiv ℝ (fun x => density r (-x)) z =
      (fderiv ℝ (density r) (-z)).comp (-ContinuousLinearMap.id ℝ Space) := h2.fderiv
  rw [h1] at h3
  rw [Newton.slope, Newton.slope, h3]
  simp

theorem slope_density_zero {r : ℝ} (hr : 0 < r) (i : Fin 3) {z : Space} (hz : 3 / 2 * r < ‖z‖) :
    Newton.slope (density r) i z = 0 := by
  have h1 : density r =ᶠ[𝓝 z] fun _ => 0 :=
    ((continuous_norm.tendsto z).eventually_const_lt hz).mono fun w hw => density_zero hr hw.le
  rw [Newton.slope, h1.fderiv_eq]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
