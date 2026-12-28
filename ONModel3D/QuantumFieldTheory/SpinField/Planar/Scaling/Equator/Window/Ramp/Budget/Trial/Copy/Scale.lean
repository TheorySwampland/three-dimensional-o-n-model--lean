module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Word
import Mathlib.Tactic.Ring

/-! # Rescaling repeated magnetic coordinates in the Wick estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open FixedCenter.Large.Wick (matching matching_choose matching_empty resolve)

/-- A singleton uses its own factor. A pair uses both factors, so
the same multiplier applies to every matching, also for repeated labels. -/
theorem matching_scale {ι : Type} [DecidableEq ι] (S : Finset ι)
    (m : ι → ℝ) (B : ι → ι → ℝ) (w : ι → ℝ) :
    matching (fun x => w x * m x) (fun x y => w x * w y * B x y) S =
      (∏ x ∈ S, w x) * matching m B S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp only [matching_empty,prod_empty,one_mul]
    have hx := hs.choose_spec
    have hl := Finset.erase_ssubset hx
    rw [matching_choose hs,matching_choose (b := m) (Q := B) hs]
    unfold resolve
    rw [ih _ hl,← mul_prod_erase S w hx,mul_add,mul_sum]
    congr 1
    · ring
    refine sum_congr rfl fun i hi => ?_
    rw [ih _ ((Finset.erase_ssubset hi).trans hl),← mul_prod_erase _ w hi]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy
end
