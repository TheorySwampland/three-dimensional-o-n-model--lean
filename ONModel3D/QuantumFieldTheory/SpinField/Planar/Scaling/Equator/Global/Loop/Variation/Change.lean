module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two logarithmic coordinates use the same fixed opening. Keeping the
second one fixed separates the free slope from the measured payment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Geometry
open Shoulder Shoulder.Fillet UniqueCFT.Selection.WingMotion

variable {S : Finset Sweep.Site → ℝ} {M D B C β a b : ℝ}
    (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hd : 0 ≤ D) (hh : Step.HalfBound S D)
    (hi : UnitForce S B) (hg : Balance S B) (hf : ForceControl (force S) B C)
    (hβ : β ∈ Ioc 0 B) (hB : B ≤ 1/2)

include hg hβ in
theorem symmetric (x y : ℝ) : Radial.mean S β x y = Radial.mean S β y x := by
  rw [Radial.mean, Radial.mean]
  apply congrArg (· / β)
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hu' : u ∈ Ioc 0 B := ⟨hu.1,hu.2.trans hβ.2⟩
  unfold Radial.endpoint loopProfile
  rw [hg.symmetric (exp_pos x) (exp_pos y) hu', add_comm (exp x), add_comm (diskLog _ x)]

include hs hg hf hβ hB in
private theorem cost (a b y : ℝ) :
    IntervalIntegrable (fun v => payment S (exp v) (exp y) β) volume a b := by
  let μ := volume.restrict (uIoc a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hx : Observed μ exp := by
    refine ⟨measurable_exp, exp (max a b), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr hv.2
  have hp : β ≤ π / 2 := by linarith only [hβ.2,hB,pi_gt_three]
  exact intervalIntegrable_iff.mpr (observed_payment hs hg hf hx
    (Observed.const _ (exp y)) exp_pos (fun _ => exp_pos _) hβ hp).integrable

include hs he hd hh hi hg hf hβ hB in
theorem increment (a b y : ℝ) :
    Radial.mean S β b y - Radial.mean S β a y =
      π/2 * (∫ v in a..b, freeSlope S β v) +
      π * (∫ v in a..b, payment S (exp v) (exp y) β) := by
  have H : Radial.mean S β b y - Radial.mean S β a y =
      ∫ v in a..b, rate S β v y := by
    rcases le_total a b with hab | hab
    · rw [intervalIntegral.integral_of_le hab]
      exact (primitive hs he hd hh hi hg hf hβ hB y hab).2
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hab, ← neg_sub]
    exact congrArg Neg.neg (primitive hs he hd hh hi hg hf hβ hB y hab).2
  have hg' : IntervalIntegrable (freeSlope S β) volume a b := by
    simpa only [zero_add] using Potential.Slide.interval (Radial.slope_local hs β 0) a b
  have hw := cost hs hg hf hβ hB a b y
  simp only [H, rate, intervalIntegral.integral_add (hg'.const_mul _) (hw.const_mul _),
    intervalIntegral.integral_const_mul]

include hs he hd hh hi hg hf hB in
theorem change {b : ℕ → ℝ} (hb : Potential.Aperture b B) :
    Potential.Variation (Radial.mean S ∘ b) (freeSlope S ∘ b)
      (fun j t u => payment S (exp t) (exp u) (b j)) := by
  refine ⟨fun j => symmetric hg (hb.valid j),
    fun j t => Potential.Slide.interval (Radial.slope_local hs (b j) t), ?_⟩
  intro j t x y
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_comp_add_left (freeSlope S (b j)) t,
    intervalIntegral.integral_comp_add_left
      (fun u => payment S (exp u) (exp (t + y)) (b j)) t, add_zero, add_assoc,
    ← increment hs he hd hh hi hg hf (hb.valid j) hB, add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation
