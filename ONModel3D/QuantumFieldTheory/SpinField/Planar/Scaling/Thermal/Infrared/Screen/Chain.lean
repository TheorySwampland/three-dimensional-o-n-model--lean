module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Mismatch
import Mathlib.Tactic.Linarith

/-! Compose two simulations against bounded tests. Only a comparison
of three noisy panels is needed in the middle. The two end records
may contain arbitrarily many true spins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {β X M ε : ℝ} {ν : ProbabilityMeasure Ω} {Y L R : Ramp.Panel}
    {r : ℕ} {d : Ramp.Rate}

open White.Predict (continuous_vector vector_dependsOn)

variable {P Q A B : Finset Site} {δ ρ : ℝ}

theorem test {F : Gaussian.Table (Coord L) → ℝ} (X : ℝ) (hf : Test F 1) :
    Test (output X L F) 1 :=
  (Gaussian.smooth_test hf).comp (continuous_vector X L).measurable

theorem support (X : ℝ) (F : Gaussian.Table (Coord L) → ℝ) (h : L.support ⊆ P) :
    DependsOn (output X L F) (P : Set Site) := by
  intro σ τ hs
  exact congrArg (Gaussian.smooth F) (vector_dependsOn X L (fun i hi => hs i (h hi)))

private theorem errors {u v w z t : ℝ} (a : |u-v| ≤ δ) (b : |v-w| ≤ δ)
    (c : |w-z| ≤ ρ) (e : |t-z| ≤ δ) (h : 3*δ+ρ ≤ ε) : |u-t| ≤ ε := by
  rw [abs_le] at a b c e ⊢
  constructor <;> linarith

theorem chain (hL : Panel.Reads ν X L A P δ) (hR : Panel.Reads ν X R B Q δ)
    (hY : ByPanel ν X Y L R ρ) (hp : P ⊆ B) (hr : R.support ⊆ A) (hy : Y.support ⊆ A)
    (he : 3*δ+ρ ≤ ε) : Panel.Reads ν X Y P Q ε := by
  intro F hf hs
  obtain ⟨qR,hqR,h₁⟩ := hR F hf hs
  obtain ⟨qY,hqY,h₂⟩ := hY qR hqR
  refine ⟨qY,hqY,?_⟩
  intro Z hz hu
  obtain ⟨qL,hqL,h₃⟩ := hL Z hz hu
  have hb (W : Ramp.Panel) (q : Gaussian.Table (Coord W) → ℝ)
      (hq : Test q 1) (hw : W.support ⊆ A) :
      |(∫ σ, Z σ * output X W q σ ∂ν.toMeasure) -
        ∫ σ, output X L qL σ * output X W q σ ∂ν.toMeasure| ≤ δ := by
    have hh := h₃ _ (test X hq) (support X q hw)
    simp only [mul_comm (output X W q _)] at hh
    exact hh
  exact errors (h₁ Z hz (hu.mono (Finset.coe_subset.mpr hp))) (hb R qR hqR hr)
    (h₂ qL hqL) (hb Y qY hqY hy) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
