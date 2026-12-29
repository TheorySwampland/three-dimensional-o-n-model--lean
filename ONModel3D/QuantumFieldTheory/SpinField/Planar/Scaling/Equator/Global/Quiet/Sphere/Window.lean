module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! The constant source on the three-sphere in a stereographic chart
whose coordinate reflection exchanges the two hemispheres. Approximate
the upper half by nonnegative test functions supported strictly inside
the original future. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Critical.Interaction Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open scoped Topology ContDiff

/-- For magnetic dimension Δ the density exponent is d = 3 - Δ. -/
def weight (d : ℝ) (x : Point 2) : ℝ := (1 + radius x ^ 2 / 4) ^ (-d)

theorem weight_pos (d : ℝ) (x : Point 2) : 0 < weight d x :=
  rpow_pos_of_pos (by positivity) _

theorem weight_le {d : ℝ} (hd : 0 ≤ d) (x : Point 2) : weight d x ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (neg_nonpos.mpr hd)

theorem smooth_radius : ContDiff ℝ ∞ (fun x : Point 2 => radius x ^ 2) := by
  simp only [radius, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  fun_prop

theorem smooth_weight (d : ℝ) : ContDiff ℝ ∞ (weight d) := by
  have h : ContDiff ℝ ∞ (fun x : Point 2 => 1 + radius x ^ 2 / 4) :=
    by have := smooth_radius; fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact h.contDiffAt.rpow_const_of_ne (by dsimp; positivity)

def cut (d : ℝ) (n : ℕ) (x : Point 2) : ℝ :=
  weight d x * smoothTransition ((n:ℝ) + 1 - radius x ^ 2) * smoothTransition (n*x 0 - 1)

theorem smooth_cut (d : ℝ) (n : ℕ) : ContDiff ℝ ∞ (cut d n) :=
  ((smooth_weight d).mul (smoothTransition.contDiff.comp (contDiff_const.sub smooth_radius))).mul
    (smoothTransition.contDiff.comp (by fun_prop))

theorem compact_cut (d : ℝ) (n : ℕ) : HasCompactSupport (cut d n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (n+1 : ℝ)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Collision.norm_le_radius _).trans (le_of_not_gt fun h => hx ?_)
  have hh := sq_nonneg (radius x - 1)
  rw [cut, smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul]

def test (d : ℝ) (n : ℕ) : RealTest :=
  (compact_cut d n).toSchwartzMap (smooth_cut d n)

theorem valid (d : ℝ) (n : ℕ) : Collision.Window (test d n) :=
  ⟨compact_cut d n, fun x => mul_nonneg
    (mul_nonneg (weight_pos d x).le (smoothTransition.nonneg _)) (smoothTransition.nonneg _)⟩

theorem le_weight (d : ℝ) (n : ℕ) (x : Point 2) : test d n x ≤ weight d x :=
  (mul_le_of_le_one_right
    (mul_nonneg (weight_pos d x).le (smoothTransition.nonneg _))
    (smoothTransition.le_one _)).trans
      (mul_le_of_le_one_right (weight_pos d x).le (smoothTransition.le_one _))

theorem support (d : ℝ) (n : ℕ) : tsupport ⇑(test d n) ⊆ future := by
  have h : tsupport ⇑(test d n) ⊆ {x : Point 2 | 1 ≤ n*x 0} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const (by fun_prop))
    change 1 ≤ n*x 0
    exact le_of_not_gt fun hx' => hx (show cut d n x = 0 by
      rw [cut, smoothTransition.zero_of_nonpos (sub_nonpos.mpr (show n*x 0 ≤ 1 from hx'.le)), mul_zero])
  intro x hx
  have he : 1 ≤ n*x 0 := h hx
  exact show 0 < x 0 from pos_of_mul_pos_right (one_pos.trans_le he) (Nat.cast_nonneg _)

theorem exhaust (d : ℝ) (x : Point 2) :
    ∀ᶠ n in atTop, test d n x = future.indicator (weight d) x := by
  by_cases hx : x ∈ future
  · have h : 0 < x 0 := hx
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (radius x ^ 2),
      (tendsto_natCast_atTop_atTop.atTop_mul_const h).eventually_ge_atTop 2] with n ha hb
    change cut d n x = _
    rw [cut, smoothTransition.one_of_one_le (by linarith only [ha]),
      smoothTransition.one_of_one_le (by linarith only [hb]), mul_one, mul_one,
      indicator_of_mem hx]
  exact Eventually.of_forall fun n => (image_eq_zero_of_notMem_tsupport
    (fun hi => hx (support d n hi))).trans (indicator_of_notMem hx _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
