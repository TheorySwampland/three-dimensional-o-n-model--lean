module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Vacuum

/-!
# Bounded versions of annulus densities

A bound on the resulting signed functional for all tests of the same
wall controls its density almost everywhere. We choose a pointwise
bounded version by setting exceptional values to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {I Ω Λ : Finset Site} {X : Observable}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ}

def trim (X : Observable) (C : ℝ) : Observable :=
  fun σ => if |X σ| ≤ C then X σ else 0

theorem trim_le (X : Observable) (hC : 0 ≤ C) (σ : SpinConfiguration 2) :
    |trim X C σ| ≤ C := by
  dsimp only [trim]
  split
  · exact ‹_›
  · rwa [abs_zero]

theorem trim_nonneg (h : ∀ σ, 0 ≤ X σ) (C : ℝ) (σ : SpinConfiguration 2) :
    0 ≤ trim X C σ := by
  dsimp only [trim]
  split
  · exact h σ
  · exact le_rfl

theorem trim_bounded (hX : IsBoundedObservable X) (hC : 0 ≤ C) :
    IsBoundedObservable (trim X C) :=
  ⟨Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hX.1) measurable_const) hX.1 measurable_const,
    C, trim_le X hC⟩

theorem trim_support (hx : DependsOn X (Λ : Set Site)) (C : ℝ) :
    DependsOn (trim X C) (Λ : Set Site) := by
  intro σ τ hστ
  simp only [trim, hx hστ]

theorem trim_ae (hX : IsBoundedObservable X) (hx : DependsOn X (Λ : Set Site))
    (hb : ∀ F, IsBoundedObservable F → DependsOn F (Λ : Set Site) →
      |∫ σ, X σ * F σ ∂ν.toMeasure| ≤ C * ∫ σ, |F σ| ∂ν.toMeasure) :
    trim X C =ᵐ[ν.toMeasure] X := by
  let H : Observable := fun σ =>
    if |X σ| ≤ C then 0 else if 0 ≤ X σ then 1 else -1
  have hh : IsBoundedObservable H := by
    refine ⟨Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hX.1) measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_const hX.1)
        measurable_const measurable_const), 1, fun σ => ?_⟩
    dsimp only [H]
    split_ifs <;> norm_num
  have hs : DependsOn H (Λ : Set Site) := by
    intro σ τ hστ
    simp only [H, hx hστ]
  let Y : Observable := fun σ => X σ * H σ - C * |H σ|
  have he (σ) : Y σ = max (|X σ| - C) 0 := by
    dsimp only [Y, H]
    split
    · rw [max_eq_right (sub_nonpos.mpr (by assumption))]
      simp
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge (by assumption)))]
      split
      · rw [abs_of_nonneg (show 0 ≤ X σ by assumption)]
        simp
      · rw [abs_of_neg (show X σ < 0 from lt_of_not_ge (by assumption))]
        simp
  have hp (σ) : 0 ≤ Y σ := (le_max_right _ _).trans_eq (he σ).symm
  have hi := ((hX.mul hh).integrable ν).sub ((hh.integrable ν).abs.const_mul C)
  have hz : ∫ σ, Y σ ∂ν.toMeasure = 0 := by
    refine le_antisymm ?_ (integral_nonneg hp)
    dsimp only [Y]
    rw [integral_sub ((hX.mul hh).integrable ν) ((hh.integrable ν).abs.const_mul C),
      integral_const_mul, sub_nonpos]
    exact (le_abs_self _).trans (hb H hh hs)
  have hae : Y =ᵐ[ν.toMeasure] 0 := (integral_eq_zero_iff_of_nonneg hp hi).mp hz
  filter_upwards [hae] with σ hσ
  have hl : |X σ| ≤ C := sub_nonpos.mp ((le_max_left _ (0 : ℝ)).trans_eq
    ((he σ).symm.trans hσ))
  exact ite_eq_left hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
