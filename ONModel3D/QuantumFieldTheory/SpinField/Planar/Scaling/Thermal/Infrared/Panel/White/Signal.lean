module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Expose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert a test of a finite exact record to a quadratic score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Screen (output)

def value (ν : ProbabilityMeasure Ω) (f g : Ω → ℝ) :=
  ∫ σ, 2 * f σ * g σ - g σ * g σ ∂ν.toMeasure

variable {ν : ProbabilityMeasure Ω} {f g : Ω → ℝ} {u m : ℝ}

theorem value_estimate (ν : ProbabilityMeasure Ω) (hf : Test f 1) (hg : Test g 1)
    (u : ℝ) :
    2*u * (∫ σ, g σ * f σ ∂ν.toMeasure) - u^2 ≤
      value ν f (fun σ => u * g σ) := by
  have h₁ := (hg.mul hf).integrable ν.toMeasure
  have h₂ := (square_test hg).integrable ν.toMeasure
  have hp : (∫ σ, g σ * g σ ∂ν.toMeasure) ≤ 1 :=
    (le_abs_self _).trans ((square_test hg).mean ν.toMeasure)
  unfold value
  simp_rw [show ∀ σ, 2*f σ*(u*g σ) - u*g σ*(u*g σ) =
    2*u*(g σ*f σ) - u^2*(g σ*g σ) from fun σ => by ring]
  rw [integral_sub (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul]
  exact sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg _) hp) _

theorem value_signal {S : Finset Site} (hf : Test f 1) (hg : Test g 1)
    (hd : DependsOn g (S : Set Site)) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hm : 4*u < |m|) {c : ℝ} (hc : 0 ≤ c)
    (he : |m - ∫ σ, g σ * f σ ∂ν.toMeasure| ≤ 4 * Real.sqrt c) :
    ∃ q : Ω → ℝ, Test q 1 ∧ DependsOn q (S : Set Site) ∧
      6*u^2 - 16*c ≤ value ν f q := by
  let y := ∫ σ, g σ * f σ ∂ν.toMeasure
  have hu₀ : (u - 4*Real.sqrt c)^2 ≥ 0 := sq_nonneg _
  have ht : 8*u*Real.sqrt c ≤ u^2 + 16*c := by
    nlinarith only [hu₀,Real.sq_sqrt hc]
  have aux (a : ℝ) (ha : |a| ≤ 1) (hy : u*(4*u - 4*Real.sqrt c) ≤ a*y)
      (ha' : |a| = u) :
      ∃ q : Ω → ℝ, Test q 1 ∧ DependsOn q (S : Set Site) ∧
        6*u^2 - 16*c ≤ value ν f q := by
    refine ⟨fun σ => a*g σ,⟨measurable_const.mul hg.1, fun σ => ?_⟩, ?_,?_⟩
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg.2 σ)).trans ha
    · intro σ τ h
      exact congrArg (fun x => a*x) (hd h)
    refine le_trans ?_ (value_estimate ν hf hg a)
    change _ ≤ 2*a*y - a^2
    nlinarith only [ht,hy,show a^2 = u^2 by rw [← ha',sq_abs]]
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  change -(4*Real.sqrt c) ≤ m-y at h₁
  change m-y ≤ 4*Real.sqrt c at h₂
  rcases le_total 0 m with hp|hp
  · rw [abs_of_nonneg hp] at hm
    exact aux u (by rwa [abs_of_nonneg hu])
      (mul_le_mul_of_nonneg_left (by linarith only [hm,h₂]) hu) (abs_of_nonneg hu)
  rw [abs_of_nonpos hp] at hm
  refine aux (-u) (by rwa [abs_neg,abs_of_nonneg hu]) ?_ (by rw [abs_neg,abs_of_nonneg hu])
  rw [neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [hm,h₁]) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
