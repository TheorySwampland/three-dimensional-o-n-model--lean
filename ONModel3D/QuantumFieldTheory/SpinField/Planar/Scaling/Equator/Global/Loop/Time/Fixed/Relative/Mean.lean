module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Secant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! At any interior opening the mean convex force differs from the same
time integral by a quantity paid only by the local slope error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Relative

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Slide (mean)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p ε δ b r X : ℝ}
    {H Z : ℝ → ℝ}

theorem mean_bound (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hε : ε ∈ Ioc (0:ℝ) (1/16)) (hn : ∀ t, 0 ≤ H t)
    (hi : ∀ a b, IntervalIntegrable H volume a b)
    (hz : ∀ a b, IntervalIntegrable Z volume a b)
    (hs : ∀ t, ∀ c ∈ Ioc 0 ε, |freeSlope (entropy ν) c t-Z t| ≤ 8*H t*(c/ε)^(-p))
    (hδ : 0 < δ) (hb : b ∈ Icc δ ε) (hx : r < X) (hr : 0 < r) :
    |r * mean (Same.force (entropy ν) r X) b - r/(2*(X-r)) *
      (∫ t in log r..log X, straightLog (entropy ν) t - pairLog (entropy ν) t - Z t)| ≤
        4*(δ/ε)^(-p) * (r/(X-r)*(∫ t in log r..log X, H t)) := by
  have hb' := hδ.trans_le hb.1
  have hε' := hε.1
  have hd := sub_pos.mpr hx
  have hX := log_le_log hr hx.le
  have hm := Glide.secant hν hr hx.le
    (show b ∈ Ioc (0:ℝ) (1/4) from ⟨hb',by linarith only [hε.2,hb.2]⟩)
  let S := entropy ν
  let G (t : ℝ) := straightLog S t - pairLog S t
  let F (t : ℝ) := Z t - freeSlope S b t
  have hg : IntervalIntegrable G volume (log r) (log X) :=
    ((Probe.Straight.ceiling_continuous (Plane.strip hν)).sub
      (Probe.Straight.reading_continuous (Plane.strip hν))).intervalIntegrable _ _
  have hu := slope_integrable hν b (log r) (log X)
  have hv := hz (log r) (log X)
  have hf : IntervalIntegrable F volume (log r) (log X) := hv.sub hu
  have he : r * mean (Same.force S r X) b - r/(2*(X-r)) *
        (∫ t in log r..log X, G t - Z t) =
      r/(2*(X-r)) * (∫ t in log r..log X, F t) := by
    change (X-r) * mean (Same.force S r X) b =
      (∫ t in log r..log X, G t - freeSlope S b t)/2 at hm
    rw [intervalIntegral.integral_sub hg hu] at hm
    rw [intervalIntegral.integral_sub hg hv]
    unfold F
    rw [intervalIntegral.integral_sub hv hu]
    field_simp
    linarith only [hm]
  have hf' : (∫ t in log r..log X, |F t|) ≤
      8*(δ/ε)^(-p) * (∫ t in log r..log X, H t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hX hf.abs ((hi _ _).const_mul _) ?_
    intro t _
    dsimp only [F,S]
    rw [abs_sub_comm]
    refine (hs t b ⟨hb',hb.2⟩).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (div_pos hδ hε')
        (div_le_div_of_nonneg_right hb.1 hε'.le) (neg_nonpos.mpr hp.le))
      (by norm_num)) (hn _)
  change |r * mean (Same.force S r X) b - r/(2*(X-r)) *
    (∫ t in log r..log X, G t - Z t)| ≤ _
  rw [he,abs_mul,abs_of_pos (show 0 < r/(2*(X-r)) by positivity)]
  exact (mul_le_mul_of_nonneg_left
    ((intervalIntegral.abs_integral_le_integral_abs hX).trans hf') (by positivity)).trans_eq
      (by rw [mul_comm 2 (X-r),← div_div]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Relative
end
