module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Differential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the true logarithmic derivative of the gain along a
short interval. All scales on the interval have a common lower
bound from the two endpoint positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile (gain amp amp_pos amp_ratio gain_pos)
open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource cut_one cut_smooth cut_compact)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {G : Frame} {B L : ℝ}

open Equator.Quiet.Profile (codim smooth_zero bump bump_smooth bump_compact
  bump_deriv_support bump_deriv_zero)
open Source.Insertion (gain_hasDerivAt_exp)

theorem codim_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ A > (0:ℝ), ∀ T, |codim ν T| ≤ A := by
  obtain ⟨C,hC,h⟩ := smooth_zero hν
  let A := C * ∫ v, |deriv bump v|
  have hA : 0 ≤ A := mul_nonneg hC.le (integral_nonneg fun _ => abs_nonneg _)
  have hc := (contDiff_infty_iff_deriv.mp bump_smooth).2.continuous
  refine ⟨3+A,by positivity,fun T => ?_⟩
  have he := abs_le.mp (h hc bump_compact.deriv (fun _ => bump_deriv_support) bump_deriv_zero T)
  unfold codim
  unfold A at *
  exact abs_le.mpr ⟨by linarith only [he.1,hA],by linarith only [he.2,hA]⟩

theorem Units.segment (h : Units t s x v K) {p q : Point 2} (hp : dist p q ≤ 1)
    (hw : L ∈ uIcc (lengthLog t s x v p) (lengthLog t s x v q)) :
    (1+‖q‖)^2 ≤ (4 * lengthCost K)*exp L := by
  have hm : 1+‖q‖ ≤ 2*(1+‖p‖) := by
    have he := norm_le_norm_add_norm_sub p q
    rw [dist_eq_norm] at hp
    linarith only [he,hp,norm_nonneg p]
  have hc := zero_lt_one.trans_le (lengthCost_one h.one)
  have he (a : Point 2) (ha : lengthLog t s x v a ≤ L) :=
    (h.length a).1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) hc.le)
  rcases min_le_iff.mp hw.1 with hl|hl
  · linarith only [he p hl,pow_le_pow_left₀ (by positivity) hm 2]
  linarith only [he q hl,sq_nonneg (1+‖q‖)]

theorem Units.gain_slope (h : Units t s x v K) (hν : IsFreeBoundaryState betaChi ν)
    (hb : scalePrice ν B) (ha : ∀ T, |codim ν T| ≤ C) (T : ℝ) {p q : Point 2}
    (hp : dist p q ≤ 1) :
    |gain ν T (exp (lengthLog t s x v p)) - gain ν T (exp (lengthLog t s x v q))| ≤
      C*(B^2*(4*lengthCost K)^3) * chartDecay q * (2*K^2*dist p q) := by
  have hc := (abs_nonneg _).trans (ha 0)
  have hl : 1 ≤ 4 * lengthCost K := by linarith only [lengthCost_one h.one]
  have hf (r : ℝ) := gain_hasDerivAt_exp hν T r
  have he (r : ℝ) (hr : r ∈ uIcc (lengthLog t s x v p) (lengthLog t s x v q)) :
      ‖-codim ν (T+r) * gain ν T (exp r)‖ ≤ C*(B^2*(4*lengthCost K)^3) * chartDecay q := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (gain_pos (exp_pos r)),mul_assoc]
    exact mul_le_mul (ha _) (hb.gain_le hl (h.segment hp hr) T) (gain_pos (exp_pos r)).le hc
  have hm := (convex_uIcc (lengthLog t s x v p) (lengthLog t s x v q)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hf r).hasDerivWithinAt) he right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hm
  have hj := zero_lt_one.trans_le (lengthCost_one h.one)
  have hy := chartDecay_pos q
  exact hm.trans (mul_le_mul_of_nonneg_left (h.log_lipschitz p q) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
