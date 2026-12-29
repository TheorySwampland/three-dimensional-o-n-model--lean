module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Benefit
import Mathlib.Tactic.Linarith

/-! Bounds for old-answer moments tested against a retained exterior angle record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion

open MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open scoped BigOperators
local notation "Ω" => SpinConfiguration 2

variable {ι : Type*} {μ : Measure Ω} [IsFiniteMeasure μ] {W : Finset Site}
    {x : ι → Ω → ℝ} {B : Finset ι → ℝ}

/-- A uniform bound on each nonempty signal product against exterior tests. -/
def MomentBound (μ : Measure Ω) (W : Finset Site) (x : ι → Ω → ℝ) (B : Finset ι → ℝ) :
    Prop :=
  ∀ S : Finset ι, S.Nonempty → ∀ (u : Ω → ℝ) (A : ℝ), Test u A →
    DependsOn u (W : Set Site) → (∀ σ, 0 ≤ u σ) →
    |∫ σ, (∏ i ∈ S, x i σ) * u σ ∂μ| ≤ B S * ∫ σ, u σ ∂μ

theorem product_test (hx : ∀ i, Test (x i) 1) (S : Finset ι) :
    Test (fun σ => ∏ i ∈ S, x i σ) 1 := by
  refine ⟨Finset.measurable_prod _ fun i _ => (hx i).1, fun σ => ?_⟩
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => (hx i).2 σ)

theorem MomentBound.of_predict (hx : ∀ i, Test (x i) 1)
    (h : ∀ S : Finset ι, S.Nonempty → ∀ᵐ σ ∂μ,
      |predict μ W (fun τ => ∏ i ∈ S, x i τ) σ| ≤ B S) :
    MomentBound μ W x B := by
  intro S hS u A hu hl hp
  let g : Ω → ℝ := fun σ => ∏ i ∈ S, x i σ
  have hg := product_test hx S
  rw [pair μ (L := W) (f := g) hg hu hl]
  calc
    _ ≤ ∫ σ, |predict μ W g σ * u σ| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := μ) (f := fun σ => predict μ W g σ * u σ)
    _ ≤ ∫ σ, B S * u σ ∂μ := by
      apply integral_mono_ae ((predict_test μ W hg).mul hu |>.integrable μ).abs
        ((hu.integrable μ).const_mul _)
      filter_upwards [h S hS] with σ hσ
      rw [abs_mul, abs_of_nonneg (hp σ)]
      exact mul_le_mul_of_nonneg_right hσ (hp σ)
    _ = _ := integral_const_mul _ _

theorem MomentBound.signed (h : MomentBound μ W x B) (hx : ∀ i, Test (x i) 1)
    (S : Finset ι) (hS : S.Nonempty) {u : Ω → ℝ} {A : ℝ} (hu : Test u A)
    (hl : DependsOn u (W : Set Site)) :
    |∫ σ, (∏ i ∈ S, x i σ) * u σ ∂μ| ≤ B S * ∫ σ, |u σ| ∂μ := by
  let p : Ω → ℝ := fun σ => max (u σ) 0
  let n : Ω → ℝ := fun σ => max (-u σ) 0
  let g : Ω → ℝ := fun σ => ∏ i ∈ S, x i σ
  have hp (σ) : 0 ≤ p σ := le_max_right _ _
  have hn (σ) : 0 ≤ n σ := le_max_right _ _
  have hp' : Test p A := ⟨hu.1.max measurable_const, fun σ => by
    rw [abs_of_nonneg (hp σ)]
    exact max_le ((le_abs_self _).trans (hu.2 σ)) ((abs_nonneg _).trans (hu.2 σ))⟩
  have hn' : Test n A := ⟨hu.1.neg.max measurable_const, fun σ => by
    rw [abs_of_nonneg (hn σ)]
    exact max_le ((neg_le_abs _).trans (hu.2 σ)) ((abs_nonneg _).trans (hu.2 σ))⟩
  have hpL : DependsOn p (W : Set Site) := fun _ _ he => congrArg (fun t : ℝ => max t 0) (hl he)
  have hnL : DependsOn n (W : Set Site) := fun _ _ he => congrArg (fun t : ℝ => max (-t) 0) (hl he)
  have hg : Test g 1 := product_test hx S
  have he (σ) : g σ * u σ = g σ * p σ - g σ * n σ := by
    dsimp [p, n]
    rw [← mul_sub, max_zero_sub_eq_self]
  have ha (σ) : |u σ| = p σ + n σ := by
    dsimp [p, n]
    by_cases hσ : 0 ≤ u σ
    · simp [abs_of_nonneg hσ, max_eq_left hσ, max_eq_right (neg_nonpos.mpr hσ)]
    · have hσ' := le_of_not_ge hσ
      simp [abs_of_nonpos hσ', max_eq_right hσ', max_eq_left (neg_nonneg.mpr hσ')]
  change |∫ σ, g σ * u σ ∂μ| ≤ _
  simp_rw [he, ha]
  rw [integral_sub ((hg.mul hp').integrable μ) ((hg.mul hn').integrable μ),
    integral_add (hp'.integrable μ) (hn'.integrable μ), mul_add]
  exact (abs_sub _ _).trans (add_le_add (h S hS p A hp' hpL hp) (h S hS n A hn' hnL hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion
end
