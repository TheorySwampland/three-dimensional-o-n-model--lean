module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hemisphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier.Mirror
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Radial cutoffs with an unchanged interior and their signed traces at time zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Radial

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open scoped Topology ContDiff

variable {d c Δ : ℝ} {n i : ℕ}


def profile (d : ℝ) (n : ℕ) (x : Point 2) : ℝ :=
  Sphere.weight d x * smoothTransition ((n:ℝ)+1-radius x^2)

def valueAt (d : ℝ) (n : ℕ) (p : Plane) := profile d n (leafPoint 0 p)

def signed (d : ℝ) (n : ℕ) (p : Plane) := p 1 * valueAt d n p

theorem smooth (d : ℝ) (n : ℕ) : ContDiff ℝ ∞ (profile d n) :=
  (Sphere.smooth_weight d).mul (smoothTransition.contDiff.comp (contDiff_const.sub Sphere.smooth_radius))

theorem support (d : ℝ) (n : ℕ) : HasCompactSupport (profile d n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (n+1 : ℝ)) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (Collision.norm_le_radius _).trans (le_of_not_gt fun h => hx ?_)
  rw [profile,smoothTransition.zero_of_nonpos (by linarith only [sq_nonneg (radius x-1),h]),mul_zero]

theorem upper (d : ℝ) (n : ℕ) : Upper d 1 (profile d n) :=
  ⟨(smooth _ _).contDiffOn,fun _ => mul_nonneg (Sphere.weight_pos _ _).le (smoothTransition.nonneg _),
    fun x => (mul_le_of_le_one_right (Sphere.weight_pos d x).le
      (smoothTransition.le_one _)).trans_eq (one_mul _).symm⟩

theorem leaf_value (d : ℝ) (n : ℕ) (θ : ℝ) (p : Plane) :
    profile d n (leafPoint θ p) = valueAt d n p := by
  simp only [valueAt,profile,Sphere.weight,leafPoint_radius]

theorem value_eq (d : ℝ) (n : ℕ) {p : Plane} (h : ‖p‖^2 ≤ n) :
    valueAt d n p = (1+‖p‖^2/4)^(-d) := by
  rw [valueAt,profile,Sphere.weight,leafPoint_radius,
    smoothTransition.one_of_one_le (by linarith only [h]),mul_one]

theorem reverse_norm (p : Plane) : ‖reversePlane p‖ = ‖p‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_two,Fin.sum_univ_two,
    reversePlane_zero,reversePlane_one,norm_neg]

theorem reverse_value (d : ℝ) (n : ℕ) (p : Plane) :
    valueAt d n (reversePlane p) = valueAt d n p := by
  simp only [valueAt,profile,Sphere.weight,leafPoint_radius,reverse_norm]

theorem signed_smooth (d : ℝ) (n : ℕ) : ContDiff ℝ ∞ (signed d n) := by
  have hl : ContDiff ℝ ∞ (leafPoint 0) := by
    have h₁ : ContDiff ℝ ∞ fun y : Point 2 => Matrix.mulVec (tiltMatrix 0) y :=
      (Matrix.mulVecLin (tiltMatrix 0)).toContinuousLinearMap.contDiff
    exact h₁.comp (Rigid.Special.Axis.Reading.event.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))
  exact (show ContDiff ℝ ∞ fun p : Plane => p 1 by fun_prop).mul ((smooth d n).comp hl)

theorem signed_compact (d : ℝ) (n : ℕ) : HasCompactSupport (signed d n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Plane) (n+1 : ℝ)) fun p hp => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  refine le_of_not_gt fun h => hp ?_
  rw [signed,valueAt,profile,leafPoint_radius,
    smoothTransition.zero_of_nonpos (by linarith only [sq_nonneg (‖p‖-1),h]),mul_zero,mul_zero]

theorem bound (d : ℝ) (n i : ℕ) (x : Point 2) :
    (upper d n).cut i x ≤ 1*Sphere.weight d x :=
  (mul_le_of_le_one_right ((upper d n).nonneg x) (curb_le i x)).trans ((upper d n).le x)

theorem flat (d : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (p : Plane) :
    ∀ᶠ i in atTop, leaf i ((upper d n).cut i) θ p = max (p 1) 0 * valueAt d n p := by
  rcases le_or_gt (p 1) 0 with hp|hp
  · exact .of_forall fun i => by
      rw [leaf,smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos i.cast_nonneg hp),
        mul_zero,zero_mul,max_eq_right hp,zero_mul]
  have he : leafPoint θ p ∈ future := by
    change 0 < leafPoint θ p 0
    rw [leafPoint_zero]
    exact mul_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) hp
  filter_upwards [curb_eventually he,
    (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually_ge_atTop 1] with i hi hm
  rw [leaf,Upper.cut_apply,hi,leaf_value,smoothTransition.one_of_one_le hm,mul_one,mul_one,
    max_eq_left hp.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Radial
end
