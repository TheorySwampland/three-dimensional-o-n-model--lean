module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Excess
import Mathlib.Tactic.Linarith

/-! # Weight of a rejected joint record under the actual sign and Gaussian law -/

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
    (A : Finset Tag) (p : Sample) (Q : Finset Site) (v : ℝ)

/-- Mean excess of the likelihood with the additional wall pinned. -/
def wallExcess : ℝ :=
  ∫ x, excess v (ratio ν X U (J ∪ Q) D A (fill Q (p,x)) - 1)
    ∂reading ν X U J ∅ ∅ p Q

theorem wallExcess_nonneg : 0 ≤ wallExcess ν X U J D A p Q v :=
  integral_nonneg fun _ => excess_nonneg _ _

theorem integrable_wallExcess :
    Integrable (fun x => excess v (ratio ν X U (J ∪ Q) D A (fill Q (p,x)) - 1))
      (reading ν X U J ∅ ∅ p Q) :=
  ((continuous_excess v).comp
    ((continuous_ratio_next ν X U J D A p Q).sub continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem wallExcess_lower :
    8 * deviation ν X U J D A p Q / v ≤ 1 + wallExcess ν X U J D A p Q v := by
  let t := fun x => ratio ν X U (J ∪ Q) D A (fill Q (p,x)) - 1
  let μ := reading ν X U J ∅ ∅ p Q
  have hc : Continuous t := (continuous_ratio_next ..).sub continuous_const
  have hi : Integrable (fun x => 8 * |t x| / v) μ :=
    ((continuous_const.mul hc.abs).div_const _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' : Integrable (fun x => excess v (t x)) μ := integrable_wallExcess ..
  have ht : (∫ x, 8 * |t x| / v ∂μ) ≤ ∫ x, (1 + excess v (t x)) ∂μ :=
    integral_mono hi ((integrable_const 1).add hi') fun x => excess_lower v (t x)
  rw [integral_div,integral_const_mul,integral_add (integrable_const _) hi',
    integral_const,probReal_univ,one_smul] at ht
  exact ht

variable (j : Tag)

/-- One wall test and both signal coordinates. -/
def totalExcess : ℝ :=
  wallExcess ν X U J D A p Q v + excess v (innovation ν X U J D A p j 0) +
    excess v (innovation ν X U J D A p j 1)

theorem totalExcess_nonneg : 0 ≤ totalExcess ν X U J D A p Q v j :=
  add_nonneg (add_nonneg (wallExcess_nonneg ..) (excess_nonneg ..)) (excess_nonneg ..)

variable {v}

theorem bad_one_le (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1) (hp : p ∈ bad ν X U J D A j Q v) :
    1 ≤ totalExcess ν X U J D A p Q v j := by
  by_contra! h
  refine not_bad ν X D A p j hq hv' ?_ hp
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

theorem ratio_le_excess (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1)
    (hp : p ∈ bad ν X U J D A j Q v) :
    ratio ν X U J D A p ≤ 2 * totalExcess ν X U J D A p Q v j := by
  have h₁ := bad_one_le ν X U J D A p Q j hq hv hv' hp
  have h₂ := (div_le_iff₀ hv).mp (wallExcess_lower ν X U J D A p Q v)
  have h₃ := (abs_le.mp (ratio_sub_one_le ν X D A p hq)).2
  have h₄ := h₂.trans (mul_le_of_le_one_right
    (add_nonneg zero_le_one (wallExcess_nonneg ..)) hv')
  have h₅ : wallExcess ν X U J D A p Q v ≤ totalExcess ν X U J D A p Q v j :=
    le_trans (le_add_of_nonneg_right (excess_nonneg ..)) (le_add_of_nonneg_right (excess_nonneg ..))
  linarith

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
