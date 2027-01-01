module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Source
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A compact cutoff by spherical height preserves all spatial great-circle reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar


open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ d T R : ℝ} {n : ℕ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

def height (x : Point 2) := x 0 * Sphere.weight 1 x

theorem smooth : ContDiff ℝ ∞ height :=
  (by fun_prop : ContDiff ℝ ∞ (fun x : Point 2 => x 0)).mul (Sphere.smooth_weight _)

theorem invariant (w : ℂ) (h : R^2 = 4 + ‖w‖^2) {x : Point 2} (hx : x ∈ future) :
    height (Disk.turn w R x) = height x := by
  have he : Disk.turn w R x 0 = Disk.factor w R x * x 0 := by
    change Disk.factor w R x * (x 0 - 0) + 0 = _; rw [sub_zero,add_zero]
  rw [height,height,he,Disk.great_weight 1 w h x hx,Real.rpow_one]
  ring

def cutoff (d T : ℝ) (n : ℕ) (x : Point 2) :=
  T * Sphere.weight d x * smoothTransition (n * height x - 1)

theorem smooth_cut (d T : ℝ) (n : ℕ) : ContDiff ℝ ∞ (cutoff d T n) :=
  (contDiff_const.mul (Sphere.smooth_weight _)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul smooth).sub contDiff_const))

theorem compact (d T : ℝ) (n : ℕ) : HasCompactSupport (cutoff d T n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (4*n : ℝ)) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (Collision.norm_le_radius _).trans (le_of_not_gt fun h => hx ?_)
  have h₁ : x 0 ≤ radius x :=
    (le_abs_self _).trans ((norm_le_pi_norm x 0).trans (Collision.norm_le_radius _))
  have h₂ : 0 ≤ radius x := (norm_nonneg _).trans (Collision.norm_le_radius _)
  have h₃ : n * height x ≤ 1 := by
    rw [height,Sphere.weight,rpow_neg (by positivity),rpow_one,← mul_assoc,← div_eq_mul_inv,
      div_le_iff₀ (by positivity),one_mul]
    linarith only [mul_le_mul_of_nonneg_left h₁ n.cast_nonneg,
      mul_le_mul_of_nonneg_right h.le h₂]
  rw [cutoff,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₃),mul_zero]

def test (d T : ℝ) (n : ℕ) : RealTest :=
  (compact d T n).toSchwartzMap (smooth_cut d T n)

theorem support (d T : ℝ) (n : ℕ) : tsupport ⇑(test d T n) ⊆ future := by
  have h : tsupport ⇑(test d T n) ⊆ {x : Point 2 | 1 ≤ n*height x} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const (continuous_const.mul smooth.continuous))
    change 1 ≤ n*height x
    exact le_of_not_gt fun h => hx (show cutoff d T n x = 0 by
      rw [cutoff,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le),mul_zero])
  intro x hx
  have he : 1 ≤ n*height x := h hx
  exact show 0 < x 0 from pos_of_mul_pos_left
    (pos_of_mul_pos_right (one_pos.trans_le he) n.cast_nonneg) (Sphere.weight_pos _ _).le

theorem upper (hT : 0 ≤ T) (d : ℝ) (n : ℕ) : Upper d T (test d T n) :=
  ⟨(smooth_cut d T n).contDiffOn,
    fun _ => mul_nonneg (mul_nonneg hT (Sphere.weight_pos _ _).le) (smoothTransition.nonneg _),
    fun _ => mul_le_of_le_one_right (mul_nonneg hT (Sphere.weight_pos _ _).le) (smoothTransition.le_one _)⟩

theorem fixed (d T : ℝ) (n : ℕ) (w : ℂ) (h : R^2 = 4 + ‖w‖^2) (x : Point 2) (hx : x ∈ future) :
    test d T n x = Disk.factor w R x ^ d * test d T n (Disk.turn w R x) := by
  change cutoff d T n x = _ * cutoff d T n _
  rw [cutoff,cutoff,invariant w h hx,Disk.great_weight d w h x hx]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar
end
