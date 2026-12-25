module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonRadial
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Functions of the Newton kernel with an arbitrary pole. The reciprocal
distance is harmonic with squared gradient its fourth power, so the Laplacian
of a function of it is the second derivative times the fourth power. The
positive part of a cube gives convex functions of class two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter Set Metric
open scoped Topology InnerProductSpace
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space axis laplacian divField)

/-- The positive part of the cube. -/
def cube (s : ℝ) : ℝ := (max s 0)^3

theorem hasDerivAt_max_pow (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^(n+2)) (((n+2 : ℕ) : ℝ) * (max s 0)^(n+1)) s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [max_eq_right h.le,zero_pow (by omega),mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [max_eq_right (le_of_lt ht),zero_pow (by omega)]
  · rw [max_self,zero_pow (by omega),mul_zero,← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr (fun t ht => ?_) ?_
      · rw [max_eq_right ht,zero_pow (by omega)]
      · rw [max_self,zero_pow (by omega)]
    · have h := (hasDerivAt_pow (n+2) (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
      rw [zero_pow (by omega),mul_zero] at h
      exact h.congr (fun t ht => by rw [max_eq_left ht]) (by rw [max_self])
  · rw [max_eq_left h.le]
    refine (hasDerivAt_pow (n+2) s).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [max_eq_left (le_of_lt ht)]

theorem hasDerivAt_cube (s : ℝ) : HasDerivAt cube (3 * (max s 0)^2) s := by
  simpa [cube] using! hasDerivAt_max_pow 1 s

theorem hasDerivAt_cube_deriv (s : ℝ) :
    HasDerivAt (fun t : ℝ => 3 * (max t 0)^2) (6 * max s 0) s := by
  refine ((hasDerivAt_max_pow 0 s).const_mul 3).congr_deriv ?_
  norm_num
  ring

theorem contDiff_cube : ContDiff ℝ 2 cube := by
  have h1 : deriv cube = fun t => 3 * (max t 0)^2 := funext fun s => (hasDerivAt_cube s).deriv
  have h2 : deriv (fun t : ℝ => 3 * (max t 0)^2) = fun s => 6 * max s 0 :=
    funext fun s => (hasDerivAt_cube_deriv s).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,contDiff_succ_iff_deriv,h1]
  refine ⟨fun s => (hasDerivAt_cube s).differentiableAt,by simp,?_⟩
  rw [contDiff_one_iff_deriv,h2]
  exact ⟨fun s => (hasDerivAt_cube_deriv s).differentiableAt,by fun_prop⟩

/-- The function `Ψ` of the reciprocal distance to `y`. -/
def radial (y : Space) (Ψ : ℝ → ℝ) (x : Space) : ℝ := Ψ ‖x-y‖⁻¹

theorem hasFDerivAt_inv_norm {x y : Space} (h : x ≠ y) :
    HasFDerivAt (fun z : Space => ‖z-y‖⁻¹) (-(‖x-y‖⁻¹)^3 • innerSL ℝ (x-y)) x := by
  have h0 : ‖x-y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have h1 := (((hasFDerivAt_id x).sub_const y).norm_sq).sqrt (pow_ne_zero 2 h0)
  have h2 := (hasDerivAt_inv (x := √(‖id x-y‖^2))
    (by simpa using h0)).comp_hasFDerivAt x h1
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv ?_
  · simp
  · ext v
    simp
    field_simp

theorem inner_axis (v : Space) (i : Fin 3) : ⟪v,axis i⟫_ℝ = v i := by
  simp [axis,EuclideanSpace.inner_single_right]

theorem slope_radial {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) {x y : Space} (h : x ≠ y) (i : Fin 3) :
    Newton.slope (radial y Ψ) i x = deriv Ψ ‖x-y‖⁻¹ * (-(‖x-y‖⁻¹)^3 * (x i - y i)) := by
  have h1 := ((hΨ.differentiable (by norm_num) ‖x-y‖⁻¹).hasDerivAt).comp_hasFDerivAt x
    (hasFDerivAt_inv_norm h)
  have h2 : fderiv ℝ (radial y Ψ) x = _ := h1.fderiv
  rw [Newton.slope,h2]
  simp [inner_axis,-inv_pow]

theorem slope_slope_radial {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) {x y : Space} (h : x ≠ y)
    (i : Fin 3) : Newton.slope (Newton.slope (radial y Ψ) i) i x =
      deriv (deriv Ψ) ‖x-y‖⁻¹ * (‖x-y‖⁻¹)^6 * (x i - y i)^2 +
        deriv Ψ ‖x-y‖⁻¹ * (3 * (‖x-y‖⁻¹)^5 * (x i - y i)^2 - (‖x-y‖⁻¹)^3) := by
  have hN := hasFDerivAt_inv_norm h
  have hd : ContDiff ℝ 1 (deriv Ψ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by simpa [one_add_one_eq_two] using hΨ)).2.2
  have h1 := ((hd.differentiable (by norm_num) ‖x-y‖⁻¹).hasDerivAt).comp_hasFDerivAt x hN
  have h2 := (hN.pow 3).neg
  have h3 : HasFDerivAt (fun z : Space => z i - y i) (EuclideanSpace.proj i : Space →L[ℝ] ℝ) x :=
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt).sub_const _
  have he : Newton.slope (radial y Ψ) i =ᶠ[𝓝 x]
      fun z => deriv Ψ ‖z-y‖⁻¹ * (-(‖z-y‖⁻¹)^3 * (z i - y i)) := by
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    exact slope_radial hΨ hz i
  have h4 := (h1.mul (h2.mul h3)).congr_of_eventuallyEq he
  have h5 : (axis i) i = 1 := by simp [axis]
  rw [Newton.slope,h4.fderiv]
  simp [inner_axis,h5,-inv_pow]
  ring

theorem laplacian_radial_of_ne {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) {x y : Space} (h : x ≠ y) :
    laplacian (radial y Ψ) x = deriv (deriv Ψ) ‖x-y‖⁻¹ * (‖x-y‖⁻¹)^4 := by
  have h0 : ‖x-y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : ∑ i, (x i - y i)^2 = ‖x-y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  simp only [laplacian,divField,slope_slope_radial hΨ h,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,hs]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- Vanishing of a profile outside an interval of positive numbers. -/
structure IsProfile (Ψ : ℝ → ℝ) (s₁ s₂ : ℝ) : Prop where
  smooth : ContDiff ℝ 2 Ψ
  left_pos : 0 < s₁
  right_pos : 0 < s₂
  left : ∀ s ≤ s₁, Ψ s = 0
  right : ∀ s, s₂ ≤ s → Ψ s = 0

variable {Ψ : ℝ → ℝ} {s₁ s₂ : ℝ}

theorem IsProfile.radial_near (h : IsProfile Ψ s₁ s₂) (y : Space) :
    radial y Ψ =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [ball_mem_nhds y (inv_pos.mpr h.right_pos)] with x hx
  rw [mem_ball,dist_eq_norm] at hx
  rcases eq_or_ne x y with rfl | hxy
  · simpa [radial] using h.left 0 h.left_pos.le
  · have h0 : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    exact h.right _ ((lt_inv_comm₀ h0 h.right_pos).mp hx).le

theorem IsProfile.contDiff_radial (h : IsProfile Ψ s₁ s₂) (y : Space) :
    ContDiff ℝ 2 (radial y Ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x y with rfl | hxy
  · exact contDiffAt_const.congr_of_eventuallyEq (h.radial_near x)
  · have h0 : x-y ≠ 0 := sub_ne_zero.mpr hxy
    exact h.smooth.contDiffAt.comp x
      (((contDiffAt_id.sub contDiffAt_const).norm ℝ h0).inv (norm_ne_zero_iff.mpr h0))

theorem IsProfile.laplacian_radial (h : IsProfile Ψ s₁ s₂) (x y : Space) :
    laplacian (radial y Ψ) x = deriv (deriv Ψ) ‖x-y‖⁻¹ * (‖x-y‖⁻¹)^4 := by
  rcases eq_or_ne x y with rfl | hxy
  · have h1 (i : Fin 3) : Newton.slope (radial x Ψ) i =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(h.radial_near x).eventuallyEq_nhds] with z hz
      rw [Newton.slope,hz.fderiv_eq]
      simp
    simp only [laplacian,divField]
    rw [Finset.sum_eq_zero fun i _ => ?_]
    · simp
    · rw [Newton.slope,(h1 i).fderiv_eq]
      simp
  · exact laplacian_radial_of_ne h.smooth hxy

theorem IsProfile.radial_eq_zero (h : IsProfile Ψ s₁ s₂) {x y : Space} (hx : s₁⁻¹ ≤ ‖x-y‖) :
    radial y Ψ x = 0 :=
  h.left _ ((inv_le_comm₀ h.left_pos ((inv_pos.mpr h.left_pos).trans_le hx)).mp hx)

theorem IsProfile.compact_radial (h : IsProfile Ψ s₁ s₂) (y : Space) :
    HasCompactSupport (radial y Ψ) := by
  refine HasCompactSupport.intro (isCompact_closedBall y s₁⁻¹) fun x hx => h.radial_eq_zero ?_
  rw [mem_closedBall,dist_eq_norm,not_le] at hx
  exact hx.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
