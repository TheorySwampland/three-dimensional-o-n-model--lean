module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Perform the signed comparison at a single actual opening.
Only the remaining nonnegative work depends on that opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

open Real Set MeasureTheory Filter StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Loop Loop.Time
open NonGaussian (betaChi)
open Plane (entropy)

def allowance (p c T B J : ℝ) (n : ℕ) :=
  price p c * ((1+T)*J) + T*(π*B) + B*variation T n*(6*π)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ProbabilityMeasure ℝ}
    {p c ε w a b T B J : ℝ} {t : ℕ → ℝ} {i : ℕ} {H Z : ℝ → ℝ}

theorem read (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    (hT : 0 < T) (n : ℕ) (hp : p ∈ Ioo (0:ℝ) 1)
    (hε : ε ∈ Ioc (0:ℝ) (1/16)) (hn : ∀ t, 0 ≤ H t)
    (hi : ∀ a b, IntervalIntegrable H volume a b)
    (hz : ∀ a b, IntervalIntegrable Z volume a b)
    (hs : ∀ t, ∀ v ∈ Ioc 0 ε, |freeSlope (entropy ν) v t-Z t| ≤ 8*H t*(v/ε)^(-p))
    (hc : 0 < c) (hw : w ∈ Icc (c*ε) (ε/32)) (ha : a ∈ Icc (w/4) (w/2))
    (hb : b ∈ Icc w (2*w))
    (hB : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T+3 → |∫ y in u..v, Z (t i+y)| ≤ B)
    (hJ : (∫ y in 0..(T+3), H (t i+y)) ≤ J) :
    |middle (entropy ν) ρ T n t 0 i + Probe.test ρ T n (t i) (shoulders (entropy ν) b a) -
      Probe.test ρ T n (t i) (Change.transfer (entropy ν) b)| ≤
        allowance p c T B J n + price p c * (∫ y in 0..T, work (entropy ν) b (t i+y)) := by
  let Y (y : ℝ) := H (t i+y)
  let W (y : ℝ) := work (entropy ν) b (t i+y)
  let D := ∫ y in 0..(T+3), Y y
  let L (y : ℝ) := price p c * (Y y + D + W y) + π*B
  have hw' := (mul_pos hc hε.1).trans_le hw.1
  have hb' : b ∈ Ioc (0:ℝ) (1/16) :=
    ⟨hw'.trans_le hb.1,by linarith only [hb.2,hw.2,hε.2]⟩
  have hy (u : ℝ) : IntervalIntegrable Y volume 0 u := by
    simpa only [sub_self,add_sub_cancel_left] using
      (hi (t i) (t i+u)).comp_add_left (t i)
  have hW : IntervalIntegrable W volume 0 T := by
    simpa only [sub_self,add_sub_cancel_left] using
      (price_integrable hν hb' (t i) (t i+T)).comp_add_left (t i)
  have hZ : IntervalIntegrable (fun y => Z (t i+y)) volume 0 T := by
    simpa only [sub_self,add_sub_cancel_left] using
      (hz (t i) (t i+T)).comp_add_left (t i)
  have hL : IntervalIntegrable L volume 0 T :=
    ((((hy T).add intervalIntegrable_const).add hW).const_mul _).add intervalIntegrable_const
  obtain ⟨ho,he⟩ := observed hν hρ hb' (show 0 ≤ a by linarith only [hw',ha.1]) T n t i
  rw [← he]
  refine (control hρ hT ho hZ hL
    (fun u hu => hB u T hu.1.le hu.2 (by linarith only))
    (window hν hp hε hn hi hz hs hc hw ha hb hB) n).trans ?_
  have hY : (∫ y in 0..T, Y y) ≤ J :=
    (intervalIntegral.integral_mono_interval le_rfl hT.le
      (show T ≤ T+3 by linarith only) (.of_forall fun y => hn (t i+y)) (hy _)).trans hJ
  have h₁ : D ≤ J := hJ
  have h₂ := price_nonneg hp hc
  have h₃ := mul_le_mul_of_nonneg_left
    (add_le_add hY (mul_le_mul_of_nonneg_left h₁ hT.le)) h₂
  change _ ≤ allowance p c T B J n + price p c * (∫ y in 0..T, W y)
  unfold L allowance
  rw [intervalIntegral.integral_add
    ((((hy T).add intervalIntegrable_const).add hW).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      ((hy T).add intervalIntegrable_const) hW,intervalIntegral.integral_add
        (hy T) intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,sub_zero]
  linarith only [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative
end
