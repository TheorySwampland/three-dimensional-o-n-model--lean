module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Cap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith

/-! Keep the source curvature fixed while the pole sensor narrows.
The projected smooth cutoff decreases with the inverse width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract

open Critical NonGaussian MeasureTheory Filter Set Real Sphere
open QFTInfra.Foundation (Point radius)
open scoped ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s L : ℝ} {x : Point 2}

theorem length_pos (hL : side s ≤ L) : 0 < L := (side_pos s).trans_le hL

theorem curvature (hs : 0 < s) (hL : side s ≤ L) : s/L^2 ∈ Ioc (0:ℝ) 1 := by
  have hp := length_pos hL
  exact ⟨div_pos hs (pow_pos hp 2),
    (div_le_div_of_nonneg_left hs.le (pow_pos (side_pos s) 2)
      (pow_le_pow_left₀ (side_pos s).le hL 2)).trans (bend_mem hs.le).2⟩

theorem curvature_closed (hs : 0 < s) (hL : side s ≤ L) : s/L^2 ∈ Icc (0:ℝ) 1 :=
  ⟨(curvature hs hL).1.le,(curvature hs hL).2⟩

theorem curvature_mul (hL : side s ≤ L) : s/L^2*L^2 = s :=
  div_mul_cancel₀ _ (pow_pos (length_pos hL) 2).ne'

theorem flat_test (hL : side s ≤ L) (x : Point 2) :
    flatWeight 3 (s/L^2) (L • x) = smoothTransition (1 - L^2 * radius x^2 / chord s x) := by
  rw [flatWeight,sub_self,neg_zero,rpow_zero,one_mul,Stress.Geometry.radius_smul
    (length_pos hL).le,mul_pow,← mul_assoc,curvature_mul hL,chord]

theorem flat_shrink (hs : 0 < s) (hL : side s ≤ L) (x : Point 2) :
    flatWeight 3 (s/L^2) (L • x) ≤ flatWeight 3 (bend s) (side s • x) := by
  rw [bend,flat_test hL,flat_test (le_refl (side s))]
  exact smoothTransition.monotone (sub_le_sub_left
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (side_pos s).le hL 2) (sq_nonneg _))
      (chord_pos hs.le x).le) _)

/-- Spherical volume in the original length coordinates. -/
def capVolume (s L : ℝ) := (L^3)⁻¹ * flatMass (s/L^2)

theorem capVolume_pos (hs : 0 < s) (hL : side s ≤ L) : 0 < capVolume s L :=
  mul_pos (inv_pos.mpr (pow_pos (length_pos hL) 3)) (flatMass_pos (curvature_closed hs hL))

private def kernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (t s L : ℝ) (x : Point 2) :=
  gain ν t (chord s x) * flatWeight 3 (s/L^2) (L • x)

theorem flat_zero (hs : 0 < s) (hL : side s ≤ L) (hx : 2 < L * ‖x‖) :
    flatWeight 3 (s/L^2) (L • x) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hm => ?_
  have hb := flatWeight_support 3 (curvature_closed hs hL) hm
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (length_pos hL).le] at hb
  exact hb.not_gt hx

theorem outside (hL : side s ≤ L) (hx : 1 < ‖x‖) : 2 < L * ‖x‖ := by
  have h := (side_ge s).trans hL
  nlinarith only [h,hx]

private theorem compact (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ)
    (hs : 0 < s) (hL : side s ≤ L) : HasCompactSupport (kernel ν t s L) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) 1) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  refine le_of_not_gt fun h => hx ?_
  rw [kernel,flat_zero hs hL (outside hL h),mul_zero]

private theorem smooth (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hs : 0 < s) (hL : side s ≤ L) :
    ContDiff ℝ ∞ (kernel ν t s L) :=
  (contDiff_iff_contDiffAt.mpr fun x => (gain_smooth hν t (chord_pos hs.le x)).comp x
    (chord_smooth s).contDiffAt).mul
    ((smooth_flatWeight 3 (curvature hs hL).1.le).comp (contDiff_const_smul L))

@[no_expose] def cap (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hs : 0 < s)
    (hL : side s ≤ L) : RealTest :=
  (compact ν t hs hL).toSchwartzMap (smooth hν t hs hL)

theorem cap_apply (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hs : 0 < s)
    (hL : side s ≤ L) (x : Point 2) :
    cap hν t hs hL x = gain ν t (chord s x) * flatWeight 3 (s/L^2) (L • x) := by
  unfold cap kernel
  rfl

variable (hν : IsFreeBoundaryState betaChi ν) (hs : 0 < s) (hL : side s ≤ L)

theorem cap_window (t : ℝ) : Collision.Window (cap hν t hs hL) :=
  ⟨compact ν t hs hL,fun x =>
    mul_nonneg (gain_pos (chord_pos hs.le x)).le (flatWeight_nonneg 3 (curvature hs hL).1.le _)⟩

theorem cap_zero (t : ℝ) (hx : 2 < L * ‖x‖) : cap hν t hs hL x = 0 := by
  rw [cap_apply,flat_zero hs hL hx,mul_zero]

theorem cap_far (t : ℝ) (x : Point 2) (hx : 1 < ‖x‖) : cap hν t hs hL x = 0 :=
  cap_zero hν hs hL t (outside hL hx)

theorem cap_shrink (t : ℝ) (x : Point 2) : cap hν t hs hL x ≤ Profile.cap hν t hs.le x := by
  rw [cap_apply,Profile.cap_apply]
  exact mul_le_mul_of_nonneg_left (flat_shrink hs hL x) (gain_pos (chord_pos hs.le x)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract
end
