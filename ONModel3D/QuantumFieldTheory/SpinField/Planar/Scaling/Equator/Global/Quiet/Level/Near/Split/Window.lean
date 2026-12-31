module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Split.Face
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smooth truncations of the exterior energy. The transition
at the separating sphere is symmetric, so the limiting window
has value one half exactly at that sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Split

open Critical Filter Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Radial (u w z den Regular)
open scoped Topology ContDiff

variable {r d U : ℝ} {x : Point 2} {f : ℝ → ℝ}

def transition (n : ℕ) (t : ℝ) :=
  (1 + smoothTransition (-((n:ℝ)+2)*t) - smoothTransition (((n:ℝ)+2)*t))/2

theorem transition_mem (n : ℕ) (t : ℝ) : transition n t ∈ Icc (0:ℝ) 1 := by
  unfold transition
  constructor
  · linarith only [smoothTransition.nonneg (-((n:ℝ)+2)*t),smoothTransition.le_one (((n:ℝ)+2)*t)]
  linarith only [smoothTransition.le_one (-((n:ℝ)+2)*t),smoothTransition.nonneg (((n:ℝ)+2)*t)]

theorem transition_zero (n : ℕ) {t : ℝ} (ht : 1/2 ≤ t) : transition n t = 0 := by
  have h : 1 ≤ ((n:ℝ)+2)*t :=
    (by linarith only [ht] : 1 ≤ 2*t).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left n.cast_nonneg) (by linarith only [ht]))
  rw [transition,neg_mul,smoothTransition.zero_of_nonpos (by linarith only [h]),
    smoothTransition.one_of_one_le h]
  norm_num

theorem transition_complement (n : ℕ) (t : ℝ) : transition n t + transition n (-t) = 1 := by
  simp only [transition,neg_mul,mul_neg,neg_neg]
  ring

theorem transition_positive {t : ℝ} (ht : 0 < t) : ∀ᶠ n in atTop, transition n t = 0 := by
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ht).eventually_ge_atTop 1] with n hn
  have h : 1 ≤ ((n:ℝ)+2)*t := by linarith only [hn,ht]
  rw [transition,neg_mul,smoothTransition.zero_of_nonpos (by linarith only [h]),
    smoothTransition.one_of_one_le h]
  norm_num

theorem transition_eventually (t : ℝ) : ∀ᶠ n in atTop, transition n t = edge t := by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · filter_upwards [transition_positive (neg_pos.mpr ht)] with n hn
    rw [edge,ite_eq_left ht]
    simpa only [hn,add_zero] using transition_complement n t
  · exact .of_forall fun n => by simp [transition,edge]
  filter_upwards [transition_positive ht] with n hn
  rw [edge,ite_eq_right ht.not_gt,ite_eq_right ht.ne',hn]

theorem transition_far (n : ℕ) (x : Point 2) (hx : radius x ≤ 1) : transition n (axis x) = 0 := by
  apply transition_zero
  rw [axis,le_div_iff₀ (Inversion.denominator_pos x),Inversion.denominator]
  have hp : 0 ≤ radius x := sqrt_nonneg _
  nlinarith only [hp,hx]

theorem coefficient_smooth (hf : Regular f) (d : ℝ) (hr : 0 < r) :
    ContDiffAt ℝ ∞ (coefficient d f) r := by
  have hw : ContDiffAt ℝ ∞ w r :=
    (contDiffAt_const.add ((contDiffAt_id.pow 2).div_const 4)).inv (Radial.den_pos r).ne'
  have hu : ContDiffAt ℝ ∞ u r := contDiffAt_id.mul hw
  have hz : ContDiffAt ℝ ∞ z r := (contDiffAt_const.mul hw).sub contDiffAt_const
  have h := hf _ (Radial.z_abs r)
  have hg : ContDiffAt ℝ ∞ (deriv f) (z r) :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  exact ((contDiffAt_const.div contDiffAt_id hr.ne').sub
    ((contDiffAt_const.mul (hu.add hz)).div_const 2)).mul (h.comp r hz) |>.add
      ((((hu.pow 2).div_const 2).sub (hu.mul hw)).mul (hg.comp r hz))

def outside (d U : ℝ) (f : ℝ → ℝ) (x : Point 2) :=
  U * Sphere.weight d x / 4 * (edge (axis x) * coefficient d f (radius x))

def clipped (d U : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : Point 2) :=
  U * Sphere.weight d x / 4 * (transition n (axis x) * coefficient d f (radius x)) *
    Sphere.round 0 n x

theorem clipped_smooth (hf : Regular f) (d U : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (clipped d U f n) := by
  have ht : ContDiff ℝ ∞ (transition n) :=
    ((contDiff_const.add (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).sub
      (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).div_const 2
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    have hh : radius x < 1 := by simp [hx,radius]
    filter_upwards [Stress.Geometry.continuous_radius.continuousAt.eventually
      (Iio_mem_nhds hh)] with y hy
    rw [clipped,transition_far n y (le_of_lt hy),zero_mul,mul_zero,zero_mul]
  have hr := Collision.radius_pos hx
  have hr' : ContDiffAt ℝ ∞ radius x := by
    have he : radius = (fun y : Point 2 => √(radius y ^ 2)) :=
      funext fun _ => (sqrt_sq (sqrt_nonneg _)).symm
    exact (Sphere.smooth_radius.contDiffAt.sqrt (sq_pos_of_pos hr).ne').congr_of_eventuallyEq
      (EventuallyEq.of_eq he)
  exact (((contDiffAt_const.mul (Sphere.smooth_weight d).contDiffAt).div_const 4).mul
    ((ht.comp axis_smooth).contDiffAt.mul ((coefficient_smooth hf d hr).comp x hr'))).mul
      ((Sphere.round 0 n).smooth ⊤).contDiffAt

theorem clipped_compact (d U : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    HasCompactSupport (clipped d U f n) :=
  (Ward.Round.round_compact 0 n).mul_left

def test (d U : ℝ) (hf : Regular f) (n : ℕ) : RealTest :=
  (clipped_compact d U f n).toSchwartzMap (clipped_smooth hf d U n)

theorem off (d U : ℝ) (hf : Regular f) (n : ℕ) : (0 : Point 2) ∉ tsupport ⇑(test d U hf n) := by
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  have hh : radius 0 < 1 := by simp [radius]
  filter_upwards [Stress.Geometry.continuous_radius.continuousAt.eventually
    (Iio_mem_nhds hh)] with y hy
  change clipped d U f n y = 0
  rw [clipped,transition_far n y (le_of_lt hy),zero_mul,mul_zero,zero_mul]

theorem eventually_clipped (d U : ℝ) (f : ℝ → ℝ) (x : Point 2) :
    ∀ᶠ n in atTop, clipped d U f n x = outside d U f x := by
  filter_upwards [transition_eventually (axis x),tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (radius x ^ 2)] with n hn hh
  have he : Sphere.weight 0 x = 1 := by rw [Sphere.weight,neg_zero,rpow_zero]
  rw [clipped,hn,Sphere.round_apply,he,
    smoothTransition.one_of_one_le (by linarith only [hh]),mul_one,mul_one,outside]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Split
end
