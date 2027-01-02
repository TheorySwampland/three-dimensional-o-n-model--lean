module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Leave half of the width for changes of scale within each branch, and half for the joint volume of the retained residues. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Network Network.Diagram Real
open Depth.Radial.Magnetic.Word.Restore.Product (branchRate branchRate_pos branchRate_gap)
open Network.Flow (gapRate gapRate_pos markPrice markPrice_pos)
open Shield.Raw.Gate (discount)
open UniqueCFT.Report (Law)
open scoped Classical ENNReal

variable {Ω ι I Z : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype Z]
    {μ : Measure Ω} {P : Layout Volume.Space Ω} {A B L C K η E : ℝ}
    {S : Finset ι} {w : ι → Flow.Family} {D : ι → ℝ}
    {X : ∀ i, Branch (Flow.form (Flow.kinds (w i))) → Ω → ℝ}

def chainRate (η B : ℝ) := markPrice B * exp (η/2)

theorem chainRate_pos (η : ℝ) (hB : 0 < B) : 0 < chainRate η B :=
  mul_pos (markPrice_pos hB) (exp_pos _)

theorem chainRate_lower (hη : 0 ≤ η) (hB : 0 < B) :
    markPrice B ≤ chainRate η B :=
  le_mul_of_one_le_right (markPrice_pos hB).le (one_le_exp (div_nonneg hη zero_le_two))

theorem chainRate_le (hη : η ≤ 1) (hB : 1 ≤ B) : chainRate η B ≤ 1 := by
  rw [chainRate,markPrice,mul_assoc,← exp_add]
  exact (mul_le_of_le_one_left (exp_pos _).le
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hB))).trans
      (exp_le_one_iff.mpr (by linarith only [hη]))

theorem reserve_slot (hC : 0 ≤ C) (hB : 0 < B) (hη : 0 < η)
    (D : ℝ) (w : Flow.Family) :
    exp (branchRate η B * Flow.gaps w.2 D) *
      scaleWeight C (chainRate η B) 0 (η/2*gapRate B) D w ≤
    scaleWeight C (markPrice B) η (η*gapRate B) D w := by
  let n := Flow.count w.2
  let u := Flow.gaps w.2 D
  have hu : 0 ≤ u := Volume.nonneg _ _ _
  have hx : branchRate η B * u ≤ η/2 * gapRate B * u :=
    mul_le_mul_of_nonneg_right (branchRate_gap _ _) hu
  have hh : branchRate η B * u + (n:ℝ) * (η/2) + η/2*gapRate B*u ≤
      η*(1 + w.1 + n) + η*gapRate B*u := by
    linarith only [hx,hη,mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) w.1),
      mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]
  rw [scaleWeight,scaleWeight,chainRate,mul_pow,← exp_natCast_mul,zero_mul,zero_add]
  calc
    _ = C^w.1 * markPrice B^n *
        exp (branchRate η B * u + (n:ℝ)*(η/2) + η/2*gapRate B*u) := by
      rw [exp_add,exp_add]
      unfold u n
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh)
      (mul_nonneg (pow_nonneg hC _) (pow_nonneg (markPrice_pos hB).le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
