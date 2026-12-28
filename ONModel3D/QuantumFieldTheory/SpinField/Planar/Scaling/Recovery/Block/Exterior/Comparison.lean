module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Exterior.Wall
import Mathlib.Tactic.Ring

/-! # Comparison of two representatives on an observed set

Testing with the sign of the local prediction error compares its
first absolute moment with that of any other representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Exterior

open Critical NonGaussian MeasureTheory ProbabilityTheory StatisticalMechanics
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord vector)
open Gap.Report (Test)
open Recovery.Layer (panelCost)
open Recovery.Prediction (Represents)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {A B D : Finset Site} {Y : Ramp.Panel}
    {X d : ℝ} {F G H : Ω → ℝ}

theorem contraction {L : Set Site} {U V : Ω → ℝ} (hu : Test U 1) (hv : Test V 1)
    (hg : Test G 1) (hU : DependsOn U L) (hG : DependsOn G L)
    (h₁ : Represents ν L F U) (h₂ : Represents ν L F V) :
    (∫ σ, |U σ - G σ| ∂ν.toMeasure) ≤ ∫ σ, |V σ - G σ| ∂ν.toMeasure := by
  let H (σ : Ω) : ℝ := if U σ < G σ then -1 else 1
  have hh : Test H 1 := by
    refine ⟨Measurable.ite (measurableSet_lt hu.1 hg.1) measurable_const measurable_const,?_⟩
    intro σ
    unfold H
    split <;> simp
  have hH : DependsOn H L := by
    intro σ τ he
    unfold H
    rw [hU he,hG he]
  have hp (σ) : |U σ - G σ| = U σ * H σ - G σ * H σ := by
    unfold H
    split
    · rw [abs_of_neg (sub_neg.mpr ‹_›)]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ‹_›)),mul_one,mul_one]
  have he := (h₁ H hh hH).symm.trans (h₂ H hh hH)
  simp_rw [hp]
  rw [integral_sub ((hu.mul hh).integrable _) ((hg.mul hh).integrable _),he,
    ← integral_sub ((hv.mul hh).integrable _) ((hg.mul hh).integrable _)]
  refine integral_mono (((hv.mul hh).integrable ν.toMeasure).sub
    ((hg.mul hh).integrable ν.toMeasure))
    (((hv.integrable _).sub (hg.integrable _)).abs) fun σ => ?_
  change V σ * H σ - G σ * H σ ≤ |V σ - G σ|
  rw [← sub_mul]
  exact (le_abs_self _).trans ((abs_mul ..).trans_le
    (mul_le_of_le_one_right (abs_nonneg _) (hh.2 σ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Exterior
end
