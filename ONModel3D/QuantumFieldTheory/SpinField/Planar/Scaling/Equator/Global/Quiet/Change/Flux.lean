module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The averaged time derivative differs from the signed arm
discrepancy by a positive integrable allowance. This bounds the
oscillation of the original aperture profile on each quiet window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Set Real Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Loop.Time Loop.Time.Recovery
open Window (aperture)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z γ : ℝ} {t : ℕ → ℝ}

theorem driver_signed (hν : IsFreeBoundaryState betaChi ν)
    (h : Calm (entropy ν) α p z γ t) :
    Signed t γ (fun j => driver (entropy ν) p (aperture z j)) := by
  intro A hA
  let S := entropy ν
  have hg := ((h.mean hν).scale pi_pos.le).add
    ((Relative.motion hν h).scale (mul_pos two_pos pi_pos).le)
  obtain ⟨K,hK,hk⟩ := h.signed hν A hA
  obtain ⟨D,hD,hd⟩ := hg.upper (-A) A (neg_le_self hA)
  refine ⟨π*K+D,by positivity,?_⟩
  filter_upwards [hk,hd,hg.shifted] with j hj hj' hcost
  let x := aperture z j
  have hx := h.aperture_small j
  have hδ : exp (-γ*j) ≤ exp (-(γ/3)*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [h.gamma]) (Nat.cast_nonneg _))
  filter_upwards [hj,hj'] with i hi hi' a b hl hab hu
  have hf : IntervalIntegrable (fun u => π * gap S j (t i+u)) volume a b := by
    simpa only [add_sub_cancel_left] using
      (((gap_integrable hν j (t i+a) (t i+b)).comp_add_left (t i)).const_mul π)
  have hh : IntervalIntegrable (fun u => driver S p x (t i+u)) volume a b := by
    simpa only [add_sub_cancel_left] using (integral_of_weighted h.alpha
      (driver_weighted hν h.alpha h.power.1 hx) (t i+a) (t i+b)).comp_add_left (t i)
  refine (Recovery.perturb hl hab hu hf hh (hcost (t i) (-A) A) ?_).trans ?_
  · intro u
    have hw : 0 ≤ Fixed.motion S p x (t i+u) :=
      Solo.work_positive hν h.power.1 hx _
    rw [Fixed.driver_eq hν h.power.1 hx,add_sub_right_comm,← mul_sub]
    exact (abs_add_le ..).trans (by
      rw [abs_mul π,abs_of_pos pi_pos,abs_of_nonneg (mul_nonneg (by positivity) hw)]
      exact le_rfl)
  rw [intervalIntegral.integral_const_mul,abs_mul,abs_of_pos pi_pos,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hi a b hl hab hu) pi_pos.le)
    (hi'.trans (mul_le_mul_of_nonneg_left hδ hD))

theorem oscillation (hν : IsFreeBoundaryState betaChi ν)
    (h : Calm (entropy ν) α p z γ t) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ a b : ℝ, |a| ≤ A → |b| ≤ A →
      |profile (entropy ν) p (t i+a,aperture z j) -
        profile (entropy ν) p (t i+b,aperture z j)| ≤ K * exp (-(γ/3)*j) := by
  obtain ⟨K,hK,hb⟩ := driver_signed hν h A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with j hj
  filter_upwards [hj] with i hi a b ha hb'
  have hh (u v : ℝ) (hu : |u| ≤ A) (hv : |v| ≤ A) (h : u ≤ v) :=
    hi u v (abs_le.mp hu).1 h (abs_le.mp hv).2
  rw [driver_increment hν h.power.1 (h.aperture_small j)]
  rcases le_total b a with hba|hab
  · simpa only [intervalIntegral.integral_comp_add_left] using hh b a hb' ha hba
  rw [intervalIntegral.integral_symm,abs_neg]
  simpa only [intervalIntegral.integral_comp_add_left] using hh a b ha hb' hab

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
