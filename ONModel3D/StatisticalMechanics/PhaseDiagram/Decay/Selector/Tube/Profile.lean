module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Plane
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Shell
import Mathlib.Tactic

/-! The transverse profile of the trial function of a thin tube: the logarithm of the
distance to the axis, with its derivative, plateau/tube.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Chain (source)
open scoped InnerProductSpace Topology

variable {S : ℝ → ℝ} {κ δ r Λ η a b d : ℝ} {x y z : Space}

/-- The properties of the step. -/
structure IsStep (S : ℝ → ℝ) (κ : ℝ) : Prop where
  smooth : ContDiff ℝ 2 S
  left : ∀ t ≤ 0, S t = 0
  right : ∀ t, 1 ≤ t → S t = 1
  range : ∀ t, 0 ≤ S t ∧ S t ≤ 1
  slope : ∀ t, |deriv S t| ≤ 1 + κ
  flat : ∀ t, t ≤ 0 ∨ 1 ≤ t → deriv S t = 0

theorem exists_isStep (hκ : 0 < κ) : ∃ S, IsStep S κ := by
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := exists_step hκ
  exact ⟨S, h1, h2, h3, h4, h5, h6⟩

theorem IsStep.hasDerivAt (h : IsStep S κ) (t : ℝ) : HasDerivAt S (deriv S t) t :=
  (h.smooth.differentiable two_ne_zero t).hasDerivAt

/-- A coordinate as a linear form. -/
def proj (k : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj k

theorem abs_proj_le (k : Fin 3) (v : Space) : |v k| ≤ ‖v‖ := PiLp.norm_apply_le v k

theorem norm_proj_le (k : Fin 3) : ‖proj k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact abs_proj_le k v

/-- The square of the distance to the axis through `z`. -/
def width (z x : Space) : ℝ := (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2

theorem width_nonneg (z x : Space) : 0 ≤ width z x := by unfold width; positivity

theorem contDiff_width (z : Space) : ContDiff ℝ 2 (width z) :=
  (((proj 0).contDiff.sub contDiff_const).pow 2).add (((proj 1).contDiff.sub contDiff_const).pow 2)

theorem hasFDerivAt_width (z x : Space) : HasFDerivAt (width z)
    ((2 * (x 0 - z 0)) • proj 0 + (2 * (x 1 - z 1)) • proj 1) x := by
  have h (k : Fin 3) : HasFDerivAt (fun x : Space => (x k - z k) ^ 2)
      ((2 * (x k - z k)) • proj k) x := by
    have h1 : HasFDerivAt (fun x : Space => x k - z k) (proj k) x :=
      (proj k).hasFDerivAt.sub_const (z k)
    have h2 := h1.pow 2
    refine h2.congr_fderiv ?_
    simp
  exact (h 0).add (h 1)

theorem norm_width_le (z x : Space) :
    ‖(2 * (x 0 - z 0)) • proj 0 + (2 * (x 1 - z 1)) • proj 1‖ ≤ 2 * √(width z x) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : v 0 ^ 2 + v 1 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith [sq_nonneg (v 2)]
  have h2 : ((x 0 - z 0) * v 0 + (x 1 - z 1) * v 1) ^ 2 ≤ width z x * ‖v‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (width_nonneg z x))
    unfold width
    nlinarith [sq_nonneg ((x 0 - z 0) * v 1 - (x 1 - z 1) * v 0)]
  have h3 : |(x 0 - z 0) * v 0 + (x 1 - z 1) * v 1| ≤ √(width z x) * ‖v‖ := by
    refine (Real.abs_le_sqrt h2).trans_eq ?_
    rw [Real.sqrt_mul (width_nonneg z x), Real.sqrt_sq (norm_nonneg v)]
  have h4 : ((2 * (x 0 - z 0)) • proj 0 + (2 * (x 1 - z 1)) • proj 1) v =
      2 * ((x 0 - z 0) * v 0 + (x 1 - z 1) * v 1) := by
    have hp (k : Fin 3) : proj k v = v k := rfl
    simp only [add_apply, smul_apply, hp, smul_eq_mul]
    ring
  rw [h4, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
  linarith

/-- The logarithmic profile. -/
def level (δ r Λ : ℝ) (z x : Space) : ℝ := (Real.log r - Real.log (width z x + δ ^ 2) / 2) / Λ

/-- The transverse cutoff. -/
def across (S : ℝ → ℝ) (δ r Λ : ℝ) (z x : Space) : ℝ := S (level δ r Λ z x)

theorem width_pos (hδ : 0 < δ) (z x : Space) : 0 < width z x + δ ^ 2 := by
  have := width_nonneg z x
  positivity

theorem contDiff_level (hδ : 0 < δ) : ContDiff ℝ 2 (level δ r Λ z) :=
  (contDiff_const.sub ((((contDiff_width z).add contDiff_const).log
    fun x => (width_pos hδ z x).ne').div_const 2)).div_const Λ

theorem contDiff_across (h : IsStep S κ) (hδ : 0 < δ) : ContDiff ℝ 2 (across S δ r Λ z) :=
  h.smooth.comp (contDiff_level hδ)

/-- The derivative of the transverse cutoff is the inverse distance to the axis on a ring. -/
theorem norm_across_le (h : IsStep S κ) (hκ : 0 ≤ κ) (hδ : 0 < δ) (hr : 0 < r) (hΛ : 0 < Λ)
    (hL : Λ = Real.log r - Real.log (3 * δ)) (z x : Space) :
    ‖fderiv ℝ (across S δ r Λ z) x‖ ^ 2 ≤
      ((1 + κ) / Λ) ^ 2 * ring (2 * δ) r (x 0 - z 0, x 1 - z 1) := by
  have hw := width_pos hδ z x
  have hw0 := width_nonneg z x
  let D := (2 * (x 0 - z 0)) • proj 0 + (2 * (x 1 - z 1)) • proj 1
  have h1 : HasFDerivAt (level δ r Λ z) (-((2 * Λ)⁻¹ * (width z x + δ ^ 2)⁻¹) • D) x := by
    have h2 := (((hasFDerivAt_width z x).add_const (δ ^ 2)).log hw.ne').const_mul (2:ℝ)⁻¹
    have h3 := (h2.const_sub (Real.log r)).const_mul Λ⁻¹
    refine (h3.congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_fderiv ?_
    · simp only [level]
      ring
    · ext v
      simp only [smul_apply, neg_apply, smul_eq_mul]
      rw [mul_inv]
      ring
  have h2 : fderiv ℝ (across S δ r Λ z) x =
      deriv S (level δ r Λ z x) • (-((2 * Λ)⁻¹ * (width z x + δ ^ 2)⁻¹) • D) :=
    ((h.hasDerivAt _).comp_hasFDerivAt x h1).fderiv
  by_cases ht : level δ r Λ z x ≤ 0 ∨ 1 ≤ level δ r Λ z x
  · rw [h2, h.flat _ ht, zero_smul, norm_zero]
    exact (zero_pow two_ne_zero).trans_le (mul_nonneg (sq_nonneg _) (ring_nonneg _ _ _))
  · push Not at ht
    have h3 : Real.log (width z x + δ ^ 2) < 2 * Real.log r := by
      have := ht.1
      rw [level, div_pos_iff_of_pos_right hΛ] at this
      linarith
    have h4 : 2 * Real.log (3 * δ) < Real.log (width z x + δ ^ 2) := by
      have := ht.2
      rw [level, div_lt_one hΛ] at this
      linarith
    have h5 : width z x + δ ^ 2 < r ^ 2 := by
      have : Real.log (width z x + δ ^ 2) < Real.log (r ^ 2) := by
        rw [Real.log_pow]; push_cast; exact h3
      exact (Real.log_lt_log_iff hw (by positivity)).mp this
    have h6 : (3 * δ) ^ 2 < width z x + δ ^ 2 := by
      have : Real.log ((3 * δ) ^ 2) < Real.log (width z x + δ ^ 2) := by
        rw [Real.log_pow]; push_cast; exact h4
      exact (Real.log_lt_log_iff (by positivity) hw).mp this
    have h7 : (2 * δ) ^ 2 < width z x := by nlinarith
    have hwp : 0 < width z x := lt_trans (by positivity) h7
    have h8 : ring (2 * δ) r (x 0 - z 0, x 1 - z 1) = (width z x)⁻¹ := by
      refine indicator_of_mem ?_ _
      exact ⟨h7, by nlinarith [show width z x = (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 from rfl]⟩
    have h9 : ‖fderiv ℝ (across S δ r Λ z) x‖ ≤
        (1 + κ) * ((2 * Λ)⁻¹ * (width z x + δ ^ 2)⁻¹ * (2 * √(width z x))) := by
      rw [h2, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (2 * Λ)⁻¹ * (width z x + δ ^ 2)⁻¹)]
      exact mul_le_mul (h.slope _) (mul_le_mul_of_nonneg_left (norm_width_le z x) (by positivity))
        (by positivity) (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) h9 2).trans ?_
    have h10 : ((1 + κ) * ((2 * Λ)⁻¹ * (width z x + δ ^ 2)⁻¹ * (2 * √(width z x)))) ^ 2 =
        ((1 + κ) / Λ) ^ 2 * (width z x / (width z x + δ ^ 2) ^ 2) := by
      have h11 := Real.sq_sqrt hwp.le
      field_simp
      rw [h11]
    rw [h10, h8]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hwp]
    nlinarith [sq_nonneg δ]

/-- The transverse cutoff vanishes far from the axis, with its derivative. -/
theorem across_out (h : IsStep S κ) (hr : 0 < r) (hΛ : 0 < Λ)
    (hx : r ^ 2 ≤ width z x + δ ^ 2) : across S δ r Λ z x = 0 := by
  refine h.left _ (div_nonpos_of_nonpos_of_nonneg ?_ hΛ.le)
  have := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at this
  push_cast at this
  linarith

/-- The transverse cutoff is one near the axis. -/
theorem across_in (h : IsStep S κ) (hδ : 0 < δ) (hΛ : 0 < Λ)
    (hL : Λ = Real.log r - Real.log (3 * δ)) (hx : width z x ≤ 8 * δ ^ 2) :
    across S δ r Λ z x = 1 := by
  refine h.right _ ((one_le_div₀ hΛ).mpr ?_)
  have h1 := Real.log_le_log (width_pos hδ z x) (by nlinarith : width z x + δ ^ 2 ≤ (3 * δ) ^ 2)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial
end
