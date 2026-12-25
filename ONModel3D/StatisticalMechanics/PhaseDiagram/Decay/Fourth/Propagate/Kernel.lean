module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Laplace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The inverse distance with a smooth core, its Laplacian of compact support, and the
total mass of this Laplacian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Finset MeasureTheory Set
open scoped ContDiff Laplacian Topology

/-- The inverse square root with a smooth core. -/
def profile (t : ℝ) : ℝ := Real.smoothTransition (2*t - 1) * (√t)⁻¹

theorem profile_smooth : ContDiff ℝ ∞ profile := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  rcases lt_or_ge t (1/2) with ht | ht
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with u hu
    have hu : u < 1/2 := hu
    rw [profile,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]
  · have h0 : t ≠ 0 := by positivity
    exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.mul
      ((Real.contDiffAt_sqrt h0).inv (Real.sqrt_ne_zero'.mpr (by positivity)))

theorem profile_far {t : ℝ} (ht : 1 ≤ t) : profile t = (√t)⁻¹ := by
  rw [profile,Real.smoothTransition.one_of_one_le (by linarith),one_mul]

theorem root_deriv {t : ℝ} (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun u => (√u)⁻¹^(n+1)) (-((n+1)/2) * (√t)⁻¹^(n+3)) t := by
  have h1 := ((Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_ne_zero'.mpr ht)).pow (n+1)
  refine h1.congr_deriv ?_
  have h0 : √t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  have h2 : -(1 / (2 * √t)) / √t^2 = -(1/2) * (√t)⁻¹^3 := by field_simp
  simp only [Nat.add_sub_cancel,Pi.inv_apply]
  rw [h2,pow_add]
  push_cast
  ring

theorem profile_deriv {t : ℝ} (ht : 1 < t) : deriv profile t = -(1/2) * (√t)⁻¹^3 := by
  have he : profile =ᶠ[𝓝 t] fun u => (√u)⁻¹^(0+1) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [profile_far (le_of_lt hu),zero_add,pow_one]
  rw [he.deriv_eq,(root_deriv (by linarith) 0).deriv]
  norm_num

theorem profile_second {t : ℝ} (ht : 1 < t) : deriv (deriv profile) t = 3/4 * (√t)⁻¹^5 := by
  have he : deriv profile =ᶠ[𝓝 t] fun u => -(1/2) * (√u)⁻¹^(2+1) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact profile_deriv hu
  rw [he.deriv_eq,((root_deriv (by linarith) 2).const_mul _).deriv]
  norm_num
  ring

/-- The inverse distance with a smooth core. -/
def newton (y : Space) : ℝ := profile (‖y‖^2)

theorem newton_smooth : ContDiff ℝ ∞ newton := profile_smooth.comp (contDiff_norm_sq ℝ)

theorem coordinate_smooth (i : Fin 3) : ContDiff ℝ ∞ fun y : Space => y i :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff

theorem slope_coordinate (i : Fin 3) (y : Space) : slope (fun x => x i) i y = 1 := by
  change fderiv ℝ (EuclideanSpace.proj i : Space →L[ℝ] ℝ) y (axis i) = 1
  rw [ContinuousLinearMap.fderiv]
  simp [axis]

theorem slope_radial {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (i : Fin 3) :
    slope (fun y => F (‖y‖^2)) i = fun y => 2 * (y i * deriv F (‖y‖^2)) := by
  funext y
  have h1 := (hF.differentiable (by simp) (‖y‖^2)).hasDerivAt.comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  change fderiv ℝ (F ∘ fun y => ‖y‖^2) y (axis i) = _
  rw [h1.fderiv]
  simp [axis,EuclideanSpace.inner_single_right]
  ring

theorem laplace_radial {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (y : Space) :
    (Δ fun y : Space => F (‖y‖^2)) y =
      4 * ‖y‖^2 * deriv (deriv F) (‖y‖^2) + 6 * deriv F (‖y‖^2) := by
  have h1 : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hn : ContDiff ℝ ∞ fun y : Space => ‖y‖^2 := contDiff_norm_sq ℝ
  have hs (i : Fin 3) : slope (slope (fun y => F (‖y‖^2)) i) i y =
      4 * (y i)^2 * deriv (deriv F) (‖y‖^2) + 2 * deriv F (‖y‖^2) := by
    have hc : ContDiff ℝ ∞ fun y : Space => deriv F (‖y‖^2) := h1.comp hn
    have h0 : slope (fun _ => (2:ℝ)) i y = 0 := by simp [slope]
    rw [slope_radial hF,slope_mul contDiff_const ((coordinate_smooth i).mul hc),
      slope_mul (coordinate_smooth i) hc,slope_radial h1]
    simp only [slope_coordinate,h0]
    ring
  rw [laplace_eq (f := fun y => F (‖y‖^2)) (hF.comp hn),sum_congr rfl fun i _ => hs i,
    EuclideanSpace.real_norm_sq_eq y]
  simp only [Fin.sum_univ_three]
  ring

theorem newton_far {y : Space} (hy : 1 ≤ ‖y‖) : newton y = ‖y‖⁻¹ := by
  rw [newton,profile_far (one_le_pow₀ hy),Real.sqrt_sq (norm_nonneg _)]

theorem slope_newton {y : Space} (hy : 1 < ‖y‖) (i : Fin 3) :
    slope newton i y = -(y i) * ‖y‖⁻¹^3 := by
  unfold newton
  rw [slope_radial profile_smooth]
  simp only
  rw [profile_deriv (one_lt_pow₀ hy two_ne_zero),Real.sqrt_sq (norm_nonneg _)]
  ring

theorem laplace_newton (y : Space) : (Δ newton) y =
    4 * ‖y‖^2 * deriv (deriv profile) (‖y‖^2) + 6 * deriv profile (‖y‖^2) :=
  laplace_radial profile_smooth y

theorem density_far {r : ℝ} (hr : 1 < r) :
    4 * r^2 * deriv (deriv profile) (r^2) + 6 * deriv profile (r^2) = 0 := by
  have h : 1 < r^2 := one_lt_pow₀ hr two_ne_zero
  rw [profile_second h,profile_deriv h,Real.sqrt_sq (by linarith)]
  have : r ≠ 0 := by positivity
  field_simp
  ring

/-- The Laplacian of the smoothed inverse distance is supported in the unit ball. -/
theorem core_smooth : Smooth (Δ newton) := by
  refine ⟨?_,HasCompactSupport.intro (isCompact_closedBall (0:Space) 1) fun y hy => ?_⟩
  · have h1 := (contDiff_infty_iff_deriv.mp profile_smooth).2
    have h2 := (contDiff_infty_iff_deriv.mp h1).2
    have hn : ContDiff ℝ ∞ fun y : Space => ‖y‖^2 := contDiff_norm_sq ℝ
    rw [funext laplace_newton]
    exact ((contDiff_const.mul hn).mul (h2.comp hn)).add (contDiff_const.mul (h1.comp hn))
  · rw [laplace_newton,density_far (by simpa using hy)]

theorem core_far {y : Space} (hy : 1 < ‖y‖) : (Δ newton) y = 0 := by
  rw [laplace_newton,density_far hy]

/-- The Laplacian of the smoothed inverse distance has a nonzero mass. -/
theorem core_mass : ∫ y : Space, (Δ newton) y ≠ 0 := by
  have h1 := (contDiff_infty_iff_deriv.mp profile_smooth).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  let f : ℝ → ℝ := fun r => 4 * r^2 * deriv (deriv profile) (r^2) + 6 * deriv profile (r^2)
  have he : ∫ y : Space, (Δ newton) y = ∫ y : Space, f ‖y‖ :=
    integral_congr_ae (.of_forall laplace_newton)
  have hd (r : ℝ) : HasDerivAt (fun r => 2 * r^3 * deriv profile (r^2)) (r^2 * f r) r := by
    have hc := (h1.differentiable (by simp) (r^2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)
    refine (((hasDerivAt_pow 3 r).const_mul 2).mul hc).congr_deriv ?_
    simp only [f,Function.comp_apply]
    push_cast
    ring
  have hc : Continuous fun r => r^2 * f r := by
    have := h1.continuous
    have := h2.continuous
    fun_prop
  have hi : ∫ r in Ioi (0:ℝ), r^2 * f r = -1 := by
    have hz : ∀ r ∈ Ioi (0:ℝ) \ Ioc 0 2, r^2 * f r = 0 := fun r hr => by
      have : 2 < r := by
        by_contra h
        exact hr.2 ⟨hr.1,not_lt.mp h⟩
      simp only [f]
      rw [density_far (by linarith),mul_zero]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioc_subset_Ioi_self : Ioc (0:ℝ) 2 ⊆ Ioi 0) hz,
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _),
      profile_deriv (by norm_num),Real.sqrt_sq (by norm_num)]
    norm_num
  rw [he,integral_fun_norm_addHaar volume f]
  have hb : volume.real (Metric.ball (0:Space) 1) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume (0:Space) one_pos).ne'
      measure_ball_lt_top.ne).ne'
  simp only [finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,Nat.add_one_sub_one] at hi ⊢
  simp [hi,hb]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
