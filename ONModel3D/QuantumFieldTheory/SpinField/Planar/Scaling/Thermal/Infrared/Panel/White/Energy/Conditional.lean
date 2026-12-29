module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Gain

/-! With the previous angles fixed, the decision on the child
is a single measurable function of its true pattern. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {D L A : Finset Site} {ν : ProbabilityMeasure Ω}
    {q : Ω → ℝ} {B : ℝ}

theorem fixed_score (hν : ResamplesWindow β A ν) (ha : A ⊆ D)
    (hl : Disjoint L D) (hq : Test q B) (ho : DependsOn q (↑(L ∪ A) : Set Site))
    (g : Ω → ℝ) {σ τ : Ω} (he : ∀ i ∈ L, σ i = τ i) :
    score β D g q τ =
      ∫ y, (2 * g τ * q (fillRegion A σ y) - q (fillRegion A σ y)^2) *
        channel β ν D A τ y ∂base ν A := by
  let w := fun x => 2 * g τ * q x - q x^2
  have hw : Measurable w := (measurable_const.mul hq.1).sub (hq.1.pow_const 2)
  have hw' : DependsOn w (↑(L ∪ A) : Set Site) := by
    intro x y hxy
    unfold w
    rw [ho hxy]
  have hm : score β D g q τ = update β D w τ := by
    let ρ := (updateLaw β D τ).toMeasure
    change 2 * (g τ * ∫ x, q x ∂ρ) - (∫ x, q x * q x ∂ρ) =
      ∫ x, 2 * g τ * q x - q x ^ 2 ∂ρ
    simp only [sq]
    rw [integral_sub ((hq.integrable ρ).const_mul _) ((hq.mul hq).integrable ρ),
      integral_const_mul,mul_assoc]
  rw [hm,update_channel hν ha hl hw hw']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hy : q (fillRegion A τ y) = q (fillRegion A σ y) := by
    apply ho
    intro i hi
    by_cases h : i ∈ A
    · simp [fillRegion,h]
    simp [fillRegion,h,he i ((Finset.mem_union.mp hi).resolve_right h)]
  simp only [w,hy]

theorem conditional_score (μ : Measure Ω) [IsFiniteMeasure μ]
    (hν : ResamplesWindow β A ν) (ha : A ⊆ D) (hl : Disjoint L D)
    (hq : Test q B) (ho : DependsOn q (↑(L ∪ A) : Set Site)) (g : Ω → ℝ) :
    ∀ᵐ σ ∂μ, predict μ L (score β D g q) σ =
      ∫ τ, ∫ y, (2 * g τ * q (fillRegion A σ y) - q (fillRegion A σ y)^2) *
        channel β ν D A τ y ∂base ν A ∂(posterior μ L σ).toMeasure := by
  filter_upwards [support μ L] with σ hσ
  exact integral_congr_ae (hσ.mono fun _ he => fixed_score hν ha hl hq ho g he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy
