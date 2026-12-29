module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Ordered
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The time primitive for a single opening with the two physical radii equal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Real MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Geometry
open UniqueCFT.Selection.WingMotion (freeSlope)
open Shoulder Shoulder.Fillet

variable {S : Finset Sweep.Site → ℝ} {M B β D C : ℝ}
  (hs : StripEntropy S M) (hg : Balance S B) (hβ : β ∈ Ioc 0 B) (hB : B ≤ 1/2)

include hs hg hβ hB in
private theorem price (hf : ForceControl (force S) B C) (a b : ℝ)
    {f : ℝ → ℝ} (hm : Measurable f) (hu : ∀ v, 0 < f v)
    (hb : ∃ c, ∀ v ∈ uIoc a b, f v ≤ c) :
    IntervalIntegrable (fun v => payment S (exp v) (f v) β) volume a b := by
  let μ := volume.restrict (uIoc a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hx : Observed μ exp := by
    refine ⟨measurable_exp, exp (max a b), ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr hv.2
  have hy : Observed μ f := by
    obtain ⟨c,hc⟩ := hb
    refine ⟨hm,c,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [abs_of_pos (hu _)]
    exact hc v hv
  have hp : β ≤ π / 2 := by linarith only [hβ.2,hB,pi_gt_three]
  exact intervalIntegrable_iff.mpr (observed_payment hs hg hf hx hy exp_pos hu hβ hp).integrable

include hs hg hβ hB in
theorem shift_integrable (hf : ForceControl (force S) B C) (a b d : ℝ) :
    IntervalIntegrable (fun v => payment S (exp v) (exp (v+d)) β) volume a b :=
  price hs hg hβ hB hf a b (f := fun v => exp (v+d)) (by fun_prop)
    (fun _ => exp_pos _) ⟨exp (max a b + d), fun _ hv => exp_le_exp.mpr
      (add_le_add hv.2 le_rfl)⟩

include hs hg hβ in
theorem force_decreases :
    Antitone (fun v => force S (exp v) (exp v) β) := by
  intro s t hst
  exact (force_anti_right hs hg hβ (exp_pos t) (exp_pos s) (exp_le_exp.mpr hst)).trans
    (force_anti_left hs hg hβ (exp_pos s) (exp_pos s) (exp_le_exp.mpr hst))

include hs hg hβ hB in
theorem work_spread {v b d : ℝ} (hv : v ≤ b) (hd : 0 < d) :
    payment S (exp v) (exp (v-d)) β - payment S (exp v) (exp (v+d)) β ≤
      exp b * (force S (exp (v-d)) (exp (v-d)) β -
        force S (exp (v+d)) (exp (v+d)) β) := by
  have hl := exp_le_exp.mpr (sub_le_self v hd.le)
  have hu := exp_le_exp.mpr (le_add_of_nonneg_right (a := v) hd.le)
  have he := hl.trans hu
  refine (payment_diff hs hg hβ hB (exp_pos v) (exp_pos _) he).2.trans ?_
  exact mul_le_mul (exp_le_exp.mpr hv) (sub_le_sub
    (force_anti_left hs hg hβ (exp_pos _) (exp_pos _) hl)
    (force_anti_left hs hg hβ (exp_pos _) (exp_pos _) hu))
    (sub_nonneg.mpr (force_anti_right hs hg hβ (exp_pos _) (exp_pos _) he)) (exp_pos b).le

include hs hg hβ hB in
theorem same (he : ExteriorDecay S) (hd : 0 ≤ D) (hh : Step.HalfBound S D)
    (hi : UnitForce S B) (hf : ForceControl (force S) B C) {a b : ℝ} (hab : a ≤ b) :
    Radial.mean S β b b - Radial.mean S β a a =
      π * (∫ v in a..b, freeSlope S β v) +
        2*π * (∫ v in a..b, payment S (exp v) (exp v) β) := by
  refine diagonal (W := fun x y => payment S (exp x) (exp y) β) (C := exp b)
    (Variation.symmetric hg hβ) (Variation.increment hs he hd hh hi hg hf hβ hB)
    ?_ ?_ ?_ (force_decreases hs hg hβ) hab (shift_integrable hs hg hβ hB hf a b)
    (fun _ hv _ h => work_spread hs hg hβ hB hv.2 h)
  · intro x y
    simpa only [zero_add] using Potential.Slide.interval (Radial.slope_local hs β 0) x y
  · intro x y u
    exact price hs hg hβ hB hf x y (f := fun _ => exp u) measurable_const (fun _ => exp_pos _)
      ⟨exp u, fun _ _ => le_rfl⟩
  · intro x u v huv
    exact payment_anti hs hg hβ hB (exp_pos x) (exp_pos u) (exp_le_exp.mpr huv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
