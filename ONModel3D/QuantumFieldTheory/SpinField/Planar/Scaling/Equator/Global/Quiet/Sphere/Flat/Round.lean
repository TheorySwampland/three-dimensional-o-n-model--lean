module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Background
import Mathlib.Tactic.Linarith

/-! Smooth radial truncations of the positive background profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Set Metric Real
open QFTInfra.Foundation (Point radius)
open scoped ContDiff

variable {s R R' : ℝ}

private def roundKernel (Δ s R : ℝ) (x : Point 2) : ℝ :=
  Probe.base Δ s x * smoothTransition (2-radius x^2/R^2)

private theorem base_nonneg (Δ : ℝ) (hs : 0 ≤ s) (x : Point 2) :
    0 ≤ Probe.base Δ s x :=
  rpow_nonneg (by change 0 ≤ 1+s*radius x^2/4; positivity) _

private theorem roundKernel_zero (Δ : ℝ) (hR : 0 < R) {x : Point 2}
    (hx : 2*R ≤ radius x) : roundKernel Δ s R x = 0 := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ 2*R by positivity) hx 2
  have hd : 0 < R^2 := by positivity
  have hratio : 2 ≤ radius x^2/R^2 :=
    (le_div_iff₀ hd).mpr (by nlinarith only [hsq, sq_nonneg R])
  rw [roundKernel,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hratio),mul_zero]

private theorem roundKernel_compact (Δ s : ℝ) (hR : 0 < R) :
    HasCompactSupport (roundKernel Δ s R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (2*R)) fun x hx => ?_
  rw [mem_closedBall,dist_zero_right]
  exact (Collision.norm_le_radius x).trans (le_of_not_gt fun h =>
    hx (roundKernel_zero Δ hR h.le))

private theorem smooth_roundKernel (Δ : ℝ) (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (roundKernel Δ s R) := by
  have h : ContDiff ℝ ∞ (fun x : Point 2 => 1+s*radius x^2/4) :=
    contDiff_const.add ((contDiff_const.mul smooth_radius).div_const 4)
  have hb : ContDiff ℝ ∞ (Probe.base Δ s) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact h.contDiffAt.rpow_const_of_ne (by dsimp; positivity)
  exact hb.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub (smooth_radius.div_const (R^2))))

@[no_expose] def roundTest (Δ : ℝ) (hs : 0 ≤ s) (hR : 0 < R) : RealTest :=
  (roundKernel_compact Δ s hR).toSchwartzMap (smooth_roundKernel Δ hs)

theorem roundTest_apply (Δ : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (x : Point 2) :
    roundTest Δ hs hR x = Probe.base Δ s x * smoothTransition (2-radius x^2/R^2) := by
  unfold roundTest roundKernel
  rfl

theorem roundTest_window (Δ : ℝ) (hs : 0 ≤ s) (hR : 0 < R) :
    Collision.Window (roundTest Δ hs hR) :=
  ⟨roundKernel_compact Δ s hR,
    fun x => mul_nonneg (base_nonneg Δ hs x) (smoothTransition.nonneg _)⟩

theorem roundTest_mono (Δ : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hR' : 0 < R')
    (hRR' : R ≤ R') (x : Point 2) : roundTest Δ hs hR x ≤ roundTest Δ hs hR' x := by
  rw [roundTest_apply,roundTest_apply]
  refine mul_le_mul_of_nonneg_left (smoothTransition.monotone ?_) (base_nonneg Δ hs x)
  exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ hR.le hRR' 2)) _

theorem roundTest_le (Δ : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (x : Point 2) :
    roundTest Δ hs hR x ≤ Probe.base Δ s x := by
  rw [roundTest_apply]
  exact mul_le_of_le_one_right (base_nonneg Δ hs x) (smoothTransition.le_one _)

theorem roundTest_eq (Δ : ℝ) (hs : 0 ≤ s) (hR : 0 < R) {x : Point 2} (hx : radius x ≤ R) :
    roundTest Δ hs hR x = Probe.base Δ s x := by
  have hρ : 0 ≤ radius x := sqrt_nonneg _
  have hratio : radius x^2/R^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hρ hx 2)
  rw [roundTest_apply,smoothTransition.one_of_one_le (by linarith only [hratio]),mul_one]

theorem roundTest_zero (Δ : ℝ) (hs : 0 ≤ s) (hR : 0 < R) {x : Point 2}
    (hx : 2*R ≤ radius x) : roundTest Δ hs hR x = 0 :=
  roundKernel_zero Δ hR hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
