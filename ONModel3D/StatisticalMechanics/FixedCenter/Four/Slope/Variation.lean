module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Transfer
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Expense
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Result
import Mathlib.Tactic

/-! Single-time entropy inequalities for an absolute log moment and for
a log moment measured relative to another observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope

open MeasureTheory Filter Four.Stream
open Leaf (Side)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b t C K R D B ε s Δ : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {f g : Ω → ℝ}

theorem center (h : Moment μ f D) : Moment μ (fun x => f x - D) 0 := by
  apply Moment.of_integral
  · simp only [Real.exp_sub]
    exact h.integrable.div_const _
  simp only [Real.exp_sub, integral_div, Real.exp_zero]
  exact (div_le_one (Real.exp_pos D)).mpr h.integral_le

theorem variation [IsProbabilityMeasure ν] (he : Shift.Entropy ν μ B)
    (h : Moment μ f D) (hi : Integrable f ν) :
    (∫ x, f x ∂ν) ≤ D + B := by
  have hu := he (center h) (hi.sub' (integrable_const D)) (ae_of_all _ fun _ => le_rfl)
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at hu
  linarith only [hu]

theorem relative (he : Shift.Entropy ν μ B)
    (h : Moment μ (fun x => f x - g x) 0) (hi : Integrable f ν) (hj : Integrable g ν) :
    (∫ x, f x ∂ν) ≤ (∫ x, g x ∂ν) + B := by
  have hu := he h (hi.sub' hj) (ae_of_all _ fun _ => le_rfl)
  rw [integral_sub hi hj] at hu
  linarith only [hu]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope
end
