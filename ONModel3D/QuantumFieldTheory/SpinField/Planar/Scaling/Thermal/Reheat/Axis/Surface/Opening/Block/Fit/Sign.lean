module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Mismatch
import Mathlib.Tactic.Ring

/-! Test against the sign of the prediction error. A single finite
panel therefore represents every bounded test on the other side,
even when one of the two records is infinite. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit

open Critical NonGaussian MeasureTheory ProbabilityTheory StatisticalMechanics
open Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord vector)
open Gap.Report (Test)
open Recovery.Block.Exterior (record)
open Recovery.Prediction (Represents)
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {ν : ProbabilityMeasure Ω} {A B D : Finset Site} {Y : Ramp.Panel}
    {X d : ℝ} {F G H : Ω → ℝ}

private theorem signed {U : Ω → ℝ} (hs : Y.support ⊆ A)
    (hc : Infrared.Panel.Reads ν X Y A B d)
    (hf : Test F 1) (hF : DependsOn F (B : Set Site))
    (hu : Test U 1) (hU : DependsOn U (A : Set Site)) (hr : Represents ν (A : Set Site) F U) :
    ∃ q : Report.Gaussian.Table (Coord Y) → ℝ, Test q 1 ∧
      (∫ σ, |U σ - Report.Gaussian.smooth q (vector X Y σ)| ∂ν.toMeasure) ≤ d := by
  obtain ⟨q,hq,he⟩ := hc F hf hF
  let G := fun σ => Report.Gaussian.smooth q (vector X Y σ)
  have hg : Test G 1 :=
    (Report.Gaussian.smooth_test hq).comp (Report.White.Predict.continuous_vector X Y).measurable
  have hG : DependsOn G (A : Set Site) := by
    intro σ τ h
    exact congrArg (Report.Gaussian.smooth q)
      (((Report.White.Predict.vector_dependsOn X Y).mono (Finset.coe_subset.mpr hs)) h)
  refine ⟨q,hq,?_⟩
  let H (σ : Ω) : ℝ := if U σ < G σ then -1 else 1
  have hh : Test H 1 := by
    refine ⟨Measurable.ite (measurableSet_lt hu.1 hg.1) measurable_const measurable_const,?_⟩
    intro σ
    unfold H
    split <;> simp
  have hH : DependsOn H (A : Set Site) := by
    intro σ τ he
    unfold H
    rw [hU he,hG he]
  have hp (σ) : |U σ - G σ| = U σ * H σ - G σ * H σ := by
    unfold H
    split
    · rw [abs_of_neg (sub_neg.mpr ‹_›)]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ‹_›)),mul_one,mul_one]
  have ht := he H hh hH
  simp only [mul_comm (H _)] at ht
  rw [hr H hh hH] at ht
  change (∫ σ, |U σ - G σ| ∂ν.toMeasure) ≤ d
  simp_rw [hp]
  rw [integral_sub ((hu.mul hh).integrable _) ((hg.mul hh).integrable _)]
  exact (le_abs_self _).trans ht

theorem far (hν : IsFreeBoundaryState β ν) (hs : Y.support ⊆ A)
    (ha : A ⊆ D) (hb : B = neighborhood D \ D)
    (hc : Infrared.Panel.Reads ν X Y A B d)
    (hf : Test F 1) (hF : DependsOn F (D : Set Site)ᶜ) :
    ∃ (Z : Ω → ℝ) (q : Report.Gaussian.Table (Coord Y) → ℝ),
      Test Z 1 ∧ Represents ν (A : Set Site) F Z ∧ Test q 1 ∧
      (∫ σ, |Z σ - Report.Gaussian.smooth q (vector X Y σ)| ∂ν.toMeasure) ≤ d := by
  subst B
  obtain ⟨G,hg,hG,he⟩ := reduce hν ha hf hF
  obtain ⟨Z,hz,hZ,hr⟩ := record ν A hg
  obtain ⟨q,hq,hl⟩ := signed hs hc hg hG hz hZ hr
  exact ⟨Z,q,hz,fun U hu hU => (he U hu hU).trans (hr U hu hU),hq,hl⟩

theorem near (hν : IsFreeBoundaryState β ν) (hs : Y.support ⊆ A)
    (ha : neighborhood D \ D ⊆ A) (ha' : Disjoint A D) (hb : B ⊆ D)
    (hc : Infrared.Panel.Reads ν X Y A B d)
    (hf : Test F 1) (hF : DependsOn F (B : Set Site)) :
    ∃ (Z : Ω → ℝ) (q : Report.Gaussian.Table (Coord Y) → ℝ),
      Test Z 1 ∧ Represents ν (D : Set Site)ᶜ F Z ∧ Test q 1 ∧
      (∫ σ, |Z σ - Report.Gaussian.smooth q (vector X Y σ)| ∂ν.toMeasure) ≤ d := by
  obtain ⟨hz,hZ,he⟩ := update hν hf (hF.mono (Finset.coe_subset.mpr hb))
  have hA : (A : Set Site) ⊆ (D : Set Site)ᶜ :=
    fun _ hx hy => Finset.disjoint_left.mp ha' hx hy
  obtain ⟨q,hq,hl⟩ := signed hs hc hf hF hz (hZ.mono (Finset.coe_subset.mpr ha))
    (fun U hu h => he U hu (h.mono hA))
  exact ⟨_,q,hz,he,hq,hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit
