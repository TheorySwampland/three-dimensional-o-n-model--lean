module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Bayes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A sufficient pair of error tests for accepting a joint record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (j : Tag) (i : Fin 2)

theorem prediction_sub_le :
    |prediction ν X U J D A p j i - prediction ν X U J ∅ ∅ p j i| ≤
      |innovation ν X U J D A p j i| + |ratio ν X U J D A p - 1| * (1 / 4) := by
  let a := prediction ν X U J D A p j i
  let b := prediction ν X U J ∅ ∅ p j i
  let L := ratio ν X U J D A p
  have h : a - b = (L * a - b) - (L - 1) * a := by ring
  change |a - b| ≤ |L * a - b| + |L - 1| * (1 / 4)
  rw [h]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (prediction_bound ..) (abs_nonneg _)

def passes (Q : Finset Site) (v : ℝ) : Prop :=
  deviation ν X U J D A p Q ≤ v / 4 ∧ ∀ i, |innovation ν X U J D A p j i| ≤ v / 4

variable {U J} {Q : Finset Site} {v : ℝ}

theorem not_bad (hq : Q ⊆ U \ J) (hv : v ≤ 1)
    (h : passes ν X U J D A p j Q v) :
    p ∉ bad ν X U J D A j Q v := by
  intro hp
  apply hp
  have hi := h.1
  have hl := (ratio_sub_one_le ν X D A p hq).trans hi
  have hv' : 0 ≤ v := by linarith [abs_nonneg (ratio ν X U J D A p - 1)]
  refine ⟨(variation_le ν X D A p hq (by linarith)).trans (by linarith), fun i => ?_⟩
  have hb := (prediction_sub_le ν X U J D A p j i).trans
    (add_le_add (h.2 i) (mul_le_mul_of_nonneg_right hl (by norm_num)))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (show _ ≤ v by linarith) 2).trans
    (by nlinarith)

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
