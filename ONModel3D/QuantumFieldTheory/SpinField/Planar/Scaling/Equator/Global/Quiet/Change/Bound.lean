module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Square
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both radial masses use a single time interval for the positive
work. The signed slope is retained on the actual radial subinterval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Set Real MeasureTheory StatisticalMechanics
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T p x c w R r s A G P b q : ℝ}

theorem clock_end (hr : 0 < r) (hR : r < R) (hu : R < 2*r)
    (ht : log r ≤ s+T) : log R ≤ s+(T+2) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (hr.trans hR) hr)
  rw [log_div (hr.trans hR).ne' hr.ne'] at h
  linarith only [h,ht,(div_lt_iff₀ hr).mpr hu]

private theorem on_interval (hν : IsFreeBoundaryState betaChi ν)
    (hb : b ∈ Ioc (0:ℝ) (1/16)) (hs : s ≤ log r) (hR : log r ≤ log R)
    (hT : log R ≤ s+(T+2)) :
    (∫ v in log r..log R, Time.work (entropy ν) b v) ≤
      ∫ u in (0:ℝ)..T+2, Time.work (entropy ν) b (s+u) := by
  rw [intervalIntegral.integral_comp_add_left,add_zero]
  exact intervalIntegral.integral_mono_interval hs hR hT
    (.of_forall (Fixed.Mixed.work_pos hν hb)) (price_integrable hν hb ..)

theorem transfer_bound (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (hx : exp x ≤ 1/16)
    (hc : c ∈ Ioc (0:ℝ) 1) (hw : w ∈ Icc (c*exp x) (exp x/32))
    (hP : ∀ u : ℝ, |u| ≤ T → |profile (entropy ν) p (s+u,x) - q| ≤ P)
    (hA : ∀ u : ℝ, |u| ≤ T → angleRate (entropy ν) p (s+u,x) ≤ A)
    (hG : ∀ β ∈ Icc (c*exp x) (1*exp x), ∀ a b, -(T+2) ≤ a → a ≤ b → b ≤ T+2 →
      |∫ u in a..b, freeSlope (entropy ν) β (s+u)| ≤ G)
    (hb : b ∈ Icc w (2*w)) (hr : 0 < r) (hR : r < R) (hu : R < 2*r)
    (hs : s ≤ log r) (ht : log r ≤ s+T) :
    |transfer (entropy ν) b R r - 2*q| ≤
      (6*(1/c/p)*A + 3*π*G + 2*P) +
      12*π*((∫ u in (0:ℝ)..(T+2), Time.work (entropy ν) b (s+u)) +
        (∫ u in (0:ℝ)..(T+2), Time.work (entropy ν) (2*b) (s+u))) := by
  let S := entropy ν
  let W (β : ℝ) := ∫ u in (0:ℝ)..(T+2), Time.work S β (s+u)
  have hT : 0 ≤ T := by linarith only [hs,ht]
  have htt := clock_end hr hR hu ht
  have hle := (log_lt_log hr hR).le
  have hf : |log r-s| ≤ T := by
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    linarith only [ht]
  have h₁ := hP _ hf
  have h₂ := hA _ hf
  rw [add_sub_cancel] at h₁ h₂
  have hβ : b ∈ Icc (c*exp x) (exp x/2) :=
    ⟨hw.1.trans hb.1,by linarith only [hb.2,hw.2,exp_pos x]⟩
  have hβ' : 2*b ∈ Icc (c*exp x) (exp x) :=
    ⟨by linarith only [hβ.1,mul_pos hc.1 (exp_pos x)],by linarith only [hβ.2]⟩
  have hβ₁ : b ∈ Icc (c*exp x) (exp x) :=
    ⟨hβ.1,hβ.2.trans (half_le_self (exp_pos _).le)⟩
  have hpos {β : ℝ} (hβ : β ∈ Icc (c*exp x) (exp x)) : β ∈ Ioc (0:ℝ) (1/16) :=
    ⟨(mul_pos hc.1 (exp_pos _)).trans_le hβ.1,hβ.2.trans hx⟩
  have hn {β : ℝ} (hβ : β ∈ Icc (c*exp x) (exp x)) : 0 ≤ W β :=
    intervalIntegral.integral_nonneg (by linarith only [hT]) fun u _ =>
      Fixed.Mixed.work_pos hν (hpos hβ) _
  have hh (β : ℝ) (hβ : β ∈ Icc (c*exp x) (exp x)) (hw : W β ≤ W b + W (2*b)) :
      endpointError S p c x β (log r) (log R) ≤
        (1/c/p)*A + π/2*G + 2*π*(W b+W (2*b)) := by
    have hf := hG β (by simpa only [one_mul] using hβ) (log r-s) (log R-s)
      (by linarith only [hT,hs]) (sub_le_sub_right hle _) (by linarith only [htt])
    rw [intervalIntegral.integral_comp_add_left,add_sub_cancel,add_sub_cancel] at hf
    have hw' := (on_interval hν (hpos hβ) hs hle htt).trans hw
    have hcp := hc.1
    have hpp := hp.1
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (mul_le_mul_of_nonneg_left hf (by positivity))) (mul_le_mul_of_nonneg_left hw' (by positivity))
  have hv := hh b hβ₁ (le_add_of_nonneg_right (hn hβ'))
  have hz := hh (2*b) hβ' (le_add_of_nonneg_left (hn hβ₁))
  have ha := (abs_sub_le (Radial.endpoint S b (log r) (log R))
    (profile S p (log r,x)) q).trans (add_le_add (endpoint hν hp hx hc hβ hle) h₁)
  rw [transfer,← mul_sub,abs_mul,abs_of_pos two_pos]
  refine (mul_le_mul_of_nonneg_left ha zero_le_two).trans ?_
  change _ ≤ 6*(1/c/p)*A + 3*π*G + 2*P + 12*π*(W b+W (2*b))
  linarith only [hv,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
