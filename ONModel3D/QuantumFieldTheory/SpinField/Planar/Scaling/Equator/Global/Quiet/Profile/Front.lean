module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The round source on one lattice. The continuum power of the chord is
replaced by the actual ratio of the units at the two lengths, and the
source is cut off smoothly at a finite radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point radius)
open Collision (Window)
open Sphere
open scoped ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t s w R L : ℝ} {x : Point 2}

/-- Local length of the sphere of curvature s in flat coordinates. -/
def chord (s : ℝ) (x : Point 2) : ℝ := 1 + s*radius x^2/4

/-- Strength of the source where the local length is w. -/
def gain (ν : ProbabilityMeasure (SpinConfiguration 2)) (t w : ℝ) : ℝ :=
  (w^3)⁻¹ * (amp ν t / amp ν (t + log w))

theorem chord_ge (hs : 0 ≤ s) (x : Point 2) : 1 ≤ chord s x :=
  le_add_of_nonneg_right (by positivity)

theorem chord_pos (hs : 0 ≤ s) (x : Point 2) : 0 < chord s x := zero_lt_one.trans_le (chord_ge hs x)

theorem chord_smooth (s : ℝ) : ContDiff ℝ ∞ (chord s) :=
  contDiff_const.add ((contDiff_const.mul smooth_radius).div_const 4)

theorem gain_pos (hw : 0 < w) : 0 < gain ν t w :=
  mul_pos (by positivity) (div_pos (amp_pos ..) (amp_pos ..))

theorem gain_one (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) : gain ν t 1 = 1 := by
  rw [gain,log_one,add_zero,div_self (amp_pos ..).ne']
  norm_num

theorem amp_smooth (hν : IsFreeBoundaryState betaChi ν) : ContDiff ℝ ∞ (amp ν) :=
  ((smooth_contDiff hν bump_smooth bump_compact).div_const 2).exp

theorem gain_smooth (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hw : 0 < w) :
    ContDiffAt ℝ ∞ (gain ν t) w := by
  refine ((contDiffAt_id.pow 3).inv (pow_pos hw 3).ne').mul (contDiffAt_const.div ?_ (amp_pos ..).ne')
  exact (amp_smooth hν).contDiffAt.comp w (contDiffAt_const.add (contDiffAt_log.mpr hw.ne'))

/-- The unit costs at most the power three quarters of the chord. -/
theorem gain_bounds (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t w : ℝ, 1 ≤ w →
      C⁻¹ * (w^3)⁻¹ ≤ gain ν t w ∧ gain ν t w ≤ C * (w^2)⁻¹ := by
  obtain ⟨C,hC,h⟩ := amp_ratio hν
  refine ⟨C,hC,fun t w hw => ?_⟩
  have hp := zero_lt_one.trans_le hw
  obtain ⟨h₁,h₂⟩ := h t (log w) (log_nonneg hw)
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  · have he : exp (3/4*log w) ≤ w := by
      calc
        _ ≤ exp (log w) := exp_le_exp.mpr (by linarith only [log_nonneg hw])
        _ = w := exp_log hp
    calc
      _ ≤ (w^3)⁻¹ * (C*w) := mul_le_mul_of_nonneg_left (h₂.trans
        (mul_le_mul_of_nonneg_left he (zero_le_one.trans hC))) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp

private def kernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (t s R : ℝ) (x : Point 2) : ℝ :=
  gain ν t (chord s x) * smoothTransition (2-radius x^2/R^2)

private theorem kernel_zero (hR : 0 < R) (hx : 2*R ≤ radius x) : kernel ν t s R x = 0 := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ 2*R by positivity) hx 2
  have hratio : 2 ≤ radius x^2/R^2 :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hsq,sq_nonneg R])
  rw [kernel,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hratio),mul_zero]

private theorem kernel_compact (ν : ProbabilityMeasure (SpinConfiguration 2)) (t s : ℝ) (hR : 0 < R) :
    HasCompactSupport (kernel ν t s R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (2*R)) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Collision.norm_le_radius x).trans (le_of_not_gt fun h => hx (kernel_zero hR h.le))

private theorem kernel_smooth (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hs : 0 ≤ s) (R : ℝ) :
    ContDiff ℝ ∞ (kernel ν t s R) := by
  refine ContDiff.mul (contDiff_iff_contDiffAt.mpr fun x => ?_) (smoothTransition.contDiff.comp
    (contDiff_const.sub (smooth_radius.div_const (R^2))))
  exact (gain_smooth hν t (chord_pos hs x)).comp x (chord_smooth s).contDiffAt

/-- The source of curvature s cut off at radius R. -/
@[no_expose] def front (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hs : 0 ≤ s) (hR : 0 < R) :
    RealTest := (kernel_compact ν t s hR).toSchwartzMap (kernel_smooth hν t hs R)

variable (hν : IsFreeBoundaryState betaChi ν) (hs : 0 ≤ s) (hR : 0 < R)

theorem front_apply (t : ℝ) (x : Point 2) : front hν t hs hR x =
    gain ν t (chord s x) * smoothTransition (2-radius x^2/R^2) := by
  unfold front kernel
  rfl

theorem front_window (t : ℝ) : Window (front hν t hs hR) :=
  ⟨kernel_compact ν t s hR,fun x =>
    mul_nonneg (gain_pos (chord_pos hs x)).le (smoothTransition.nonneg _)⟩

theorem front_le (t : ℝ) (x : Point 2) : front hν t hs hR x ≤ gain ν t (chord s x) := by
  rw [front_apply]
  exact mul_le_of_le_one_right (gain_pos (chord_pos hs x)).le (smoothTransition.le_one _)

theorem front_mono (t : ℝ) (hL : 0 < L) (h : R ≤ L) (x : Point 2) :
    front hν t hs hR x ≤ front hν t hs hL x := by
  rw [front_apply,front_apply]
  refine mul_le_mul_of_nonneg_left (smoothTransition.monotone ?_) (gain_pos (chord_pos hs x)).le
  exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ hR.le h 2)) _

theorem front_eq (t : ℝ) (hx : radius x ≤ R) : front hν t hs hR x = gain ν t (chord s x) := by
  have hratio : radius x^2/R^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (sqrt_nonneg _) hx 2)
  rw [front_apply,smoothTransition.one_of_one_le (by linarith only [hratio]),mul_one]

theorem front_zero (t : ℝ) (hx : 2*R ≤ radius x) : front hν t hs hR x = 0 := by
  rw [front_apply]
  exact kernel_zero (ν := ν) (t := t) (s := s) hR hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end
