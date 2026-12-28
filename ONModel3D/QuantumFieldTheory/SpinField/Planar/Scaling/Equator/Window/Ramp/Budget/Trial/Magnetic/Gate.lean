module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Rejection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Excess
import Mathlib.Tactic.Linarith

/-! # Pointwise rejection cost under the observed sign law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (Q : Finset Site) (j : Tag) {v : ℝ}

theorem bad_one_le (hv : 0 < v) (hp : p ∈ bad ν X U J D A j Q v) :
    1 ≤ totalExcess ν X U J D A p Q v j := by
  by_contra! h
  apply hp
  have he := wallExcess_lower ν X U J D A p Q v
  have hw := wallExcess_nonneg ν X U J D A p Q v
  have h₀ := excess_nonneg v (innovation ν X U J D A p j 0)
  have h₁ := excess_nonneg v (innovation ν X U J D A p j 1)
  unfold totalExcess at h
  constructor
  · have ht : 8 * deviation ν X U J D A p Q / v ≤ 2 := by linarith
    linarith [(div_le_iff₀ hv).mp ht]
  intro i
  have ht := excess_lower v (innovation ν X U J D A p j i)
  have hi : 8 * |innovation ν X U J D A p j i| / v ≤ 2 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> linarith
  linarith [(div_le_iff₀ hv).mp hi]

variable {U J Q}

theorem evidence_le_excess (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1)
    (hp : p ∈ bad ν X U J D A j Q v) :
    evidence ν X U J D A p ≤ 2 * totalExcess ν X U J D A p Q v j := by
  have h₁ := bad_one_le ν X U J D A p Q j hv hp
  have h₂ := (div_le_iff₀ hv).mp (wallExcess_lower ν X U J D A p Q v)
  have h₃ := (abs_le.mp (evidence_sub_one_le ν X D A p hq)).2
  have h₄ := h₂.trans (mul_le_of_le_one_right
    (add_nonneg zero_le_one (wallExcess_nonneg ..)) hv')
  have h₅ : wallExcess ν X U J D A p Q v ≤ totalExcess ν X U J D A p Q v j :=
    le_trans (le_add_of_nonneg_right (excess_nonneg ..)) (le_add_of_nonneg_right (excess_nonneg ..))
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
