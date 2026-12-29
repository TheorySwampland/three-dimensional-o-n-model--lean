module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Update
import Mathlib.Tactic.Ring

/-! The exact gain of a true child is a quadratic score for its
resampled outcome. The only coefficient from the exterior is the
centered prediction on the parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {D L A C : Finset Site} {ν : ProbabilityMeasure Ω}
    {g q f : Ω → ℝ} {B : ℝ} (μ : Measure Ω) [IsFiniteMeasure μ]

theorem residual_local (L A : Finset Site) (f : Ω → ℝ) :
    DependsOn (residual μ L (L ∪ A) f) (↑(L ∪ A) : Set Site) := by
  intro σ τ he
  exact congrArg₂ (· - ·) (predict_local μ (L ∪ A) f he) (predict_local μ L f
    (fun i hi => he i (Finset.mem_union_left _ hi)))

theorem residual_product (L : Finset Site) (hf : Test f 1) (hq : Test q B)
    (ho : DependsOn q (↑(L ∪ A) : Set Site)) :
    (∫ σ, (f σ - predict μ L f σ) * q σ ∂μ) =
      ∫ σ, residual μ L (L ∪ A) f σ * q σ ∂μ := by
  simp only [residual,sub_mul]
  have hi := ((predict_test μ L hf).mul hq).integrable μ
  rw [integral_sub ((hf.mul hq).integrable μ) hi, pair μ hf hq ho,
    integral_sub (((predict_test μ (L ∪ A) hf).mul hq).integrable μ) hi]

def score (β : ℝ) (D : Finset Site) (g q : Ω → ℝ) (σ : Ω) :=
  2 * (g σ * update β D q σ) - update β D (fun τ => q τ * q τ) σ

theorem score_integrable (β : ℝ) (D : Finset Site) (hg : Test g 2) (hq : Test q 2) :
    Integrable (score β D g q) μ :=
  (((hg.mul (update_test β D hq)).integrable μ).const_mul 2).sub'
    ((update_test β D (hq.mul hq)).integrable μ)

theorem gain (hu : Stable β D μ) (hν : ResamplesWindow β A ν) (ha : A ⊆ D)
    (hl : Disjoint L D) (hc : neighborhood D \ D ⊆ C)
    (hf : Test f 1) (hof : DependsOn f (D : Set Site)ᶜ) :
    benefit μ (L ∪ A) f - benefit μ L f =
      ∫ σ, score β D (residual μ L (L ∪ C) f) (residual μ L (L ∪ A) f) σ ∂μ := by
  let q := residual μ L (L ∪ A) f
  let g := residual μ L (L ∪ C) f
  have hq : Test q 2 := residual_test μ _ _ hf
  have hg : Test g 2 := residual_test μ _ _ hf
  have he := residual_local μ L A f
  have ho : DependsOn (fun σ => f σ - predict μ L f σ) (D : Set Site)ᶜ := by
    intro σ τ hw
    exact congrArg₂ (· - ·) (hof hw) (predict_local μ L f fun i hi =>
      hw i (Finset.disjoint_left.mp hl hi))
  have hj := update_test β D hq
  have eq : (∫ σ, q σ * q σ ∂μ) = ∫ σ, g σ * update β D q σ ∂μ := by
    exact (residual_product μ L hf hq he).symm.trans
      ((hu.pair (difference hf (predict_test μ L hf)) ho hq).trans
        (residual_product μ L hf hj (update_local hν ha hl hc hq.1 he)))
  rw [← residual_square μ (show L ⊆ L ∪ A from Finset.subset_union_left) hf]
  change (∫ σ, q σ^2 ∂μ) =
    ∫ σ, 2 * (g σ * update β D q σ) - update β D (fun τ => q τ * q τ) σ ∂μ
  simp only [sq]
  rw [integral_sub (((hg.mul hj).integrable μ).const_mul _)
    ((update_test β D (hq.mul hq)).integrable μ), integral_const_mul, ← eq,
    ← hu (hq.mul hq)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy
end
