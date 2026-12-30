module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A window of the half space cut into half planes through the edge. The
trace of the window on the half plane at an angle, times the distance from
the edge, is a window of the plane at time zero. Thin slabs over these
windows, rotated back and summed over equally spaced angles, approach the
window uniformly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set Real
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Margin (slabTime slabTime_mass slabTime_nonneg slabTime_shrinks)
open Rigid.Special.Axis.Reading (event)
open scoped ContDiff Topology Matrix

variable {f : Point 2 → ℝ} {n m : ℕ} {θ A d : ℝ}

/-- The point of the half plane at the angle θ over the point p. -/
def leafPoint (θ : ℝ) (p : Plane) : Point 2 := tiltMatrix θ *ᵥ event.symm (0,p)

theorem event_symm_zero (t : ℝ) (p : Plane) : event.symm (t,p) 0 = t :=
  congrArg Prod.fst (event.apply_symm_apply (t,p))

theorem event_symm_one (t : ℝ) (p : Plane) : event.symm (t,p) 1 = p 0 :=
  congrArg (fun q : ℝ × Plane => q.2 0) (event.apply_symm_apply (t,p))

theorem event_symm_two (t : ℝ) (p : Plane) : event.symm (t,p) 2 = p 1 :=
  congrArg (fun q : ℝ × Plane => q.2 1) (event.apply_symm_apply (t,p))

theorem leafPoint_zero (θ : ℝ) (p : Plane) : leafPoint θ p 0 = sin θ * p 1 := by
  rw [leafPoint, tiltMatrix_zero, event_symm_zero, event_symm_two, mul_zero, zero_add]

theorem leafPoint_two (θ : ℝ) (p : Plane) : leafPoint θ p 2 = cos θ * p 1 := by
  rw [leafPoint, tiltMatrix_two, event_symm_zero, event_symm_two, mul_zero, zero_add]

theorem leafPoint_radius (θ : ℝ) (p : Plane) : radius (leafPoint θ p) = ‖p‖ := by
  rw [leafPoint, Stress.Geometry.interaction_radius,
    Stress.Geometry.radius_mulVec (tiltMatrix_orthogonal θ),
    ← Stress.Geometry.interaction_radius, Collision.radius_eq_length]
  have h := NonGaussian.Harmonic.Spectrum.place_sq 0 p
  rw [zero_pow two_ne_zero, zero_add] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The window on the plane that belongs to the angle θ. -/
def leaf (n : ℕ) (f : Point 2 → ℝ) (θ : ℝ) (p : Plane) : ℝ :=
  p 1 * smoothTransition (n * p 1) * f (leafPoint θ p)

theorem leafPoint_continuous : Continuous fun x : ℝ × Plane => leafPoint x.1 x.2 := by
  refine continuous_pi fun i => ?_
  have he (x : ℝ × Plane) : event.symm (0,x.2) = ![0,x.2 0,x.2 1] := by
    ext i
    fin_cases i
    · exact event_symm_zero _ _
    · exact event_symm_one _ _
    · exact event_symm_two _ _
  simp only [leafPoint, he]
  fin_cases i <;> simp [tiltMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> fun_prop

theorem leaf_smooth (hf : ContDiff ℝ ∞ f) (n : ℕ) (θ : ℝ) : ContDiff ℝ ∞ (leaf n f θ) := by
  have hl : ContDiff ℝ ∞ (leafPoint θ) := by
    have h₁ : ContDiff ℝ ∞ fun y : Point 2 => tiltMatrix θ *ᵥ y :=
      (Matrix.mulVecLin (tiltMatrix θ)).toContinuousLinearMap.contDiff
    exact h₁.comp (event.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hp : ContDiff ℝ ∞ fun p : Plane => p 1 := by fun_prop
  exact (hp.mul (smoothTransition.contDiff.comp (contDiff_const.mul hp))).mul (hf.comp hl)

theorem leaf_compact {R : ℝ} (hf : ∀ x, f x ≠ 0 → radius x ≤ R) (n : ℕ) (θ : ℝ) :
    HasCompactSupport (leaf n f θ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) R) fun p hp => ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← leafPoint_radius θ p]
  exact hf _ (right_ne_zero_of_mul hp)

theorem leaf_nonneg (hf : ∀ x, 0 ≤ f x) (n : ℕ) (θ : ℝ) (p : Plane) : 0 ≤ leaf n f θ p := by
  rcases le_or_gt (p 1) 0 with h | h
  · rw [leaf, smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg h),
      mul_zero, zero_mul]
  · exact mul_nonneg (mul_nonneg h.le (smoothTransition.nonneg _)) (hf _)

/-- The window is below the base of the weight. -/
theorem leaf_le (hf : ∀ x, 0 ≤ f x) (hA : ∀ x, f x ≤ A * Sphere.weight d x) (n : ℕ) (θ : ℝ)
    (p : Plane) : leaf n f θ p ≤ A * base d p := by
  have hw : Sphere.weight d (leafPoint θ p) = (1 + ‖p‖^2/4) ^ (-d) := by
    rw [Sphere.weight, leafPoint_radius]
  have h₁ : p 1 * smoothTransition (n * p 1) ≤ ‖p‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans (PiLp.norm_apply_le p 1)
  have h₂ := hA (leafPoint θ p)
  rw [hw] at h₂
  calc leaf n f θ p ≤ ‖p‖ * (A * (1 + ‖p‖^2/4) ^ (-d)) :=
        mul_le_mul h₁ h₂ (hf _) (norm_nonneg _)
    _ = _ := by unfold base; ring

/-- Off the plane at height one over n the window lies at positive distance
from the edge. -/
theorem leaf_support (hf : ∀ x, f x ≠ 0 → 1 ≤ n * x 0) (hθ : θ ∈ Icc 0 π) {p : Plane}
    (hp : leaf n f θ p ≠ 0) : 1 ≤ n * p 1 := by
  have h := hf _ (right_ne_zero_of_mul hp)
  rw [leafPoint_zero] at h
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hp' : 0 < p 1 := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hs (not_lt.mp hn)
    have := mul_nonpos_of_nonneg_of_nonpos (n.cast_nonneg (α := ℝ)) this
    linarith only [h,this]
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp'.le (sin_le_one θ)) n.cast_nonneg)

/-- A window outside a thin sector has no part at small angles. -/
theorem leaf_small {s : ℝ} (hf : ∀ x, f x ≠ 0 → 1 ≤ n * x 0 ∧ s * x 2 < 2 * x 0) (hs : 0 < s)
    (hs' : s ≤ 1) (hθ : θ ∈ Icc 0 π) {p : Plane} (hp : leaf n f θ p ≠ 0) : s/4 < θ := by
  have h₁ := leaf_support (fun x hx => (hf x hx).1) hθ hp
  have h₂ := (hf _ (right_ne_zero_of_mul hp)).2
  rw [leafPoint_zero, leafPoint_two] at h₂
  have hp' : 0 < p 1 := pos_of_mul_pos_right (one_pos.trans_le h₁) n.cast_nonneg
  by_contra hn
  have hle := not_lt.mp hn
  have h₃ : s * cos θ < 2 * sin θ := by
    have : (s * cos θ) * p 1 < (2 * sin θ) * p 1 := by linarith only [h₂]
    exact lt_of_mul_lt_mul_right this hp'.le
  have h₄ := sin_le hθ.1
  have h₅ := one_sub_sq_div_two_le_cos (x := θ)
  nlinarith only [h₃,h₄,h₅,hle,hθ.1,hs,hs']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
