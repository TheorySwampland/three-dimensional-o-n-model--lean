module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Enclose the outer logarithmic radius in one fixed window.
For the signed error only the integral over the indicated subinterval
is used. The nonnegative remainder can be extended to the full window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

open MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Loop Loop.Time
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p c ε w a b s T B : ℝ}
    {H Z : ℝ → ℝ}

theorem window (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioo (0:ℝ) 1)
    (hε : ε ∈ Ioc (0:ℝ) (1/16)) (hn : ∀ t, 0 ≤ H t)
    (hi : ∀ a b, IntervalIntegrable H volume a b)
    (hz : ∀ a b, IntervalIntegrable Z volume a b)
    (hs : ∀ t, ∀ v ∈ Ioc 0 ε, |freeSlope (entropy ν) v t-Z t| ≤ 8*H t*(v/ε)^(-p))
    (hc : 0 < c) (hw : w ∈ Icc (c*ε) (ε/32)) (ha : a ∈ Icc (w/4) (w/2))
    (hb : b ∈ Icc w (2*w))
    (hB : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T+3 → |∫ y in u..v, Z (s+y)| ≤ B)
    (q : ℝ × ℝ) (hq : q ∈ Icc 0 T ×ˢ Ioo (1:ℝ) 2) :
    |error (entropy ν) b a (Probe.inner s q) (Probe.scale s q) +
        coefficient a q.2 * Z (s+q.1)| ≤
      price p c * (H (s+q.1) + (∫ y in 0..(T+3), H (s+y)) +
        work (entropy ν) b (s+q.1)) + π*B := by
  let r := exp (s+q.1)
  let R := q.2*r
  let v := log (R+2*r)
  have hr := exp_pos (s+q.1)
  have hl : r ≤ R := le_mul_of_one_le_left hr.le hq.2.1.le
  have hu : R ≤ 2*r := mul_le_mul_of_nonneg_right hq.2.2.le hr.le
  have hv₀ : s+q.1 ≤ v := by
    unfold v
    rw [← exp_le_exp,exp_log (add_pos (hr.trans_le hl) (mul_pos two_pos hr))]
    change r ≤ _
    linarith only [hl,show 0<r from hr]
  have hv₁ : v ≤ s+(T+3) := by
    have hκ : 0 < q.2+2 := by linarith only [hq.2.1]
    unfold v R r
    rw [← add_mul,log_mul hκ.ne' hr.ne',log_exp]
    linarith only [log_le_sub_one_of_pos hκ,hq.2.2,hq.1.2]
  have hj := hB q.1 (v-s) hq.1.1 (by linarith only [hv₀]) (by linarith only [hv₁])
  rw [intervalIntegral.integral_comp_add_left,add_sub_cancel] at hj
  have hh : (∫ y in (s+q.1)..v, H y) ≤ ∫ y in 0..(T+3), H (s+y) := by
    rw [intervalIntegral.integral_comp_add_left,add_zero]
    exact intervalIntegral.integral_mono_interval (le_add_of_nonneg_right hq.1.1) hv₀ hv₁
      (.of_forall hn) (hi _ _)
  have hm := point hν hp hε hn hi hz hs hc hw ha hb hr (show R ∈ Icc r (2*r) from ⟨hl,hu⟩)
  have he : (R+r)/r = q.2+1 := by
    unfold R
    rw [← add_one_mul,mul_div_cancel_right₀ _ hr.ne']
  have hlog : log r = s+q.1 := log_exp _
  rw [correction,he,hlog] at hm
  have h₁ := hm.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hh) le_rfl) (price_nonneg hp hc))
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hj).1 pi_pos.le
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hj).2 pi_pos.le
  change |error (entropy ν) b a R r + 2*π*(q.2+1)*cos a * Z (s+q.1)| ≤
    price p c * (H (s+q.1) + (∫ y in 0..(T+3), H (s+y)) +
      Shoulder.payment (entropy ν) r r b) + π*B
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative
