module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Dual.Projection
import Mathlib.Tactic.Linarith

/-! # Conditional mean square error from local residual tests

One clipped conditional expectation suffices for an observable in the
unit interval. For a signed observable the positive and negative parts
give two admissible tests. No choice of conditional versions on null
atoms enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Dual

open Critical Scaling MeasureTheory Filter
open Cell (read mean information)
local notation "Ω" => SpinConfiguration 2

variable (ν : ProbabilityMeasure Ω) (b : ℕ → Cut) (j : ℕ)
    {T : Set Site} {F : Ω → Field 2} {X Y Z : Ω → ℝ} {ε : ℝ}

private def clip (X : Ω → ℝ) (σ : Ω) := max 0 (min 1 (X σ))

private theorem clipped (hX : Measurable[information T] X) :
    Measurable (clip X) ∧ DependsOn (clip X) T ∧
      ∀ σ, clip X σ ∈ Set.Icc (0:ℝ) 1 := by
  have hm : Measurable[information T] (clip X) :=
    measurable_const.max (measurable_const.min hX)
  refine ⟨hm.mono (Cell.information_le T) le_rfl,?_,fun _ =>
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
  rw [Cell.information_eq] at hm
  exact StatisticalMechanics.CenterPlane.dependsOn_of_observed hm

private theorem interval (T : Set Site) {a : ℝ} (hi : Integrable Y ν.toMeasure)
    (hy : ∀ σ, Y σ ∈ Set.Icc a 1) :
    ∀ᵐ σ ∂ν.toMeasure, (ν.toMeasure[Y | information T]) σ ∈ Set.Icc a 1 := by
  have h₁ := condExp_mono (m := information T) (integrable_const a) hi
    (.of_forall fun σ => (hy σ).1)
  have h₂ := condExp_mono (m := information T) hi (integrable_const (1:ℝ))
    (.of_forall fun σ => (hy σ).2)
  rw [condExp_const (Cell.information_le T)] at h₁ h₂
  filter_upwards [h₁,h₂] with σ hσ hσ' using ⟨hσ,hσ'⟩

theorem bound (hF : Measurable F) (hd : DependsOn (fun σ => read b j (F σ)) T)
    (hY : Measurable Y) (hy : ∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ X : Ω → ℝ, Measurable X → DependsOn X T → (∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) →
      |∫ σ, Y σ * residual ν b j F X σ ∂ν.toMeasure| < ε) :
    (∫ σ, ((ν.toMeasure[Y | information T]) σ - mean ν b j F Y (read b j (F σ)))^2
      ∂ν.toMeasure) < ε := by
  let v := ν.toMeasure[Y | information T]
  have hi : Integrable Y ν.toMeasure := Integrable.of_bound hY.aestronglyMeasurable 1
    (.of_forall fun σ => by rw [Real.norm_eq_abs,abs_of_nonneg (hy σ).1]; exact (hy σ).2)
  have hm : Measurable[information T] v := stronglyMeasurable_condExp.measurable
  obtain ⟨hX,hT,hx⟩ := clipped hm
  have he : v =ᵐ[ν.toMeasure] clip v - (fun _ => 0) := by
    filter_upwards [interval ν T hi hy] with σ hs
    change v σ = max 0 (min 1 (v σ)) - 0
    rw [min_eq_right hs.2,max_eq_right hs.1,sub_zero]
  rw [energy ν b j (Z := fun _ => 0) hF hd hi hX hT hx measurable_const
    (by intro σ τ _; rfl) (fun _ => ⟨le_rfl,zero_le_one⟩) he]
  simpa only [Cell.residual_eq,Cell.mean,integral_zero,zero_div,sub_zero,mul_zero] using
    (lt_of_le_of_lt (le_abs_self _) (hp _ hX hT hx))

theorem signed (hF : Measurable F) (hd : DependsOn (fun σ => read b j (F σ)) T)
    (hY : Measurable Y) (hy : ∀ σ, |Y σ| ≤ 1)
    (hp : ∀ X : Ω → ℝ, Measurable X → DependsOn X T → (∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) →
      |∫ σ, Y σ * residual ν b j F X σ ∂ν.toMeasure| < ε) :
    (∫ σ, ((ν.toMeasure[Y | information T]) σ - mean ν b j F Y (read b j (F σ)))^2
      ∂ν.toMeasure) < 2*ε := by
  let v := ν.toMeasure[Y | information T]
  have hi : Integrable Y ν.toMeasure := Integrable.of_bound hY.aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hy σ))
  have hm : Measurable[information T] v := stronglyMeasurable_condExp.measurable
  obtain ⟨hX,hT,hx⟩ := clipped hm
  obtain ⟨hZ,hU,hz⟩ := clipped hm.neg
  have he : v =ᵐ[ν.toMeasure] clip v - clip (-v) := by
    filter_upwards [interval ν T hi (fun σ => abs_le.mp (hy σ))] with σ hs
    change v σ = max 0 (min 1 (v σ)) - max 0 (min 1 (-v σ))
    rw [min_eq_right hs.2,min_eq_right (neg_le.mp hs.1)]
    rcases le_total 0 (v σ) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [energy ν b j hF hd hi hX hT hx hZ hU hz he]
  linarith only [(abs_lt.mp (hp _ hX hT hx)).2,(abs_lt.mp (hp _ hZ hU hz)).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Dual
end
