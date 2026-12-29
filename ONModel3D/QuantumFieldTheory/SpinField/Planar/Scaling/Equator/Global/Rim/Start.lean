module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Invariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic starting bound for the square test

Read the envelope on radius r/8 so both of its buffers fit in
the square. At this input its history is sampled at radius r/5.
The discount on dyadic scales makes the entire future logarithmic. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump Loop.Reverse.Bootstrap
open Loop.Variation.Wedge (budget)
open StatisticalMechanics
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem discounted {f : ℝ → ℝ} {L r : ℝ}
    (hl : 0 ≤ L) (hf : ∀ u > (0:ℝ), f u ≤ L*(1+log (2+u))) (hr : 0 < r) :
    future f (r/5) ≤ 9*L*(1+log (2+r)) := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨j,rfl⟩
  have hu : 0 < r/5 := by positivity
  have hp : 0 ≤ (4/5:ℝ)^j := by positivity
  have hw : (4/5:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlog := log_nonneg (by linarith only [hr] : 1 ≤ 2+r)
  have ht := log_le_log (by positivity : 0 < 2+r/5) (by linarith only [hr] : 2+r/5 ≤ 2+r)
  have hcost := delay_weight 0 0 j
  simp only [zero_add,Nat.cast_zero,add_zero] at hcost
  have hb := mul_le_mul_of_nonneg_left ((shift_log hu j).trans
    (add_le_add_left ht (j:ℝ))) hp
  refine (mul_le_mul_of_nonneg_left (hf _ (by positivity)) hp).trans ?_
  rw [mul_left_comm,show 9*L*(1+log (2+r)) = L*(9*(1+log (2+r))) by ring]
  apply mul_le_mul_of_nonneg_left _ hl
  linarith only [hb,hcost,mul_le_mul_of_nonneg_right hw hlog,hlog,hp]

theorem log_bound (hν : IsFreeBoundaryState betaChi ν) : Rate.LogBound (G (Plane.entropy ν)) := by
  have hs := Plane.strip hν
  obtain ⟨he,_,⟨_,hK,hh⟩,_⟩ := Flat.Envelope.inputs hν
  obtain ⟨L,hL,hf⟩ := Loop.Variation.Wedge.growth hs he hK hh
  obtain ⟨_,_,hm⟩ := Flat.Envelope.budget_info hs he hK hh
  obtain ⟨A,hA,ha⟩ := (Flat.Envelope.plane hν).control hm one_pos
  obtain ⟨C,hC,hc⟩ := Flat.Envelope.thin hν
  refine ⟨C*(1+A+18*L)*3,1/8000,by positivity,by norm_num,?_⟩
  intro r q hr hq hu
  have hw : 0 < r/8 := by positivity
  have he' : q*r ≤ r/8/1000 := by linarith only [mul_le_mul_of_nonneg_right hu hr.le]
  have h := hc _ hw _ (mul_pos hq hr) he'
  rw [show 8*(r/8)/5 = r/5 by ring,
    show q*r/(r/8) = 8*q by field_simp] at h
  refine (Flat.one_mono hs.submod (show 6*(r/8)/5 ≤ r by linarith only [hr])
    (show 4*(r/8) ≤ r by linarith only [hr]) (r/8) (q*r)).trans (h.trans ?_)
  have hl := log_nonneg (by linarith only [hr] : 1 ≤ 2+r)
  have htop := ha _ (show 0 < r/5 by positivity)
  rw [one_mul] at htop
  have hh' := discounted hL hf hr
  have hb : 1+(peak (Plane.entropy ν) (r/5) + future (budget (Plane.entropy ν)) (r/5))
      ≤ (1+A+18*L)*(1+log (2+r)) := by
    linarith only [htop,hh',hl,mul_nonneg hA hl]
  have hv : √(8*q) ≤ 3*√q := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      (sqrt_nonneg _)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb hC.le) hv (sqrt_nonneg _)
    (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
