module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mean price of separation and the loss in replacing the
exact record can be used at their respective second orders. The
result is a single bounded answer on the new Gaussian strip. -/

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

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def Transfers (ν : ProbabilityMeasure Ω) (X : ℝ) (Y : Ramp.Panel)
    (ρ : ProbabilityMeasure ι) (A : ι → Finset Site) (e : ℝ) (f : Ω → ℝ) : Prop :=
  ∀ q : ι → Ω → ℝ, (∀ i, Test (q i) 1) → (∀ i, DependsOn (q i) (A i : Set Site)) →
    ∃ b : Query Y, Test b 1 ∧ (∫ i, value ν f (q i) ∂ρ.toMeasure) ≤
      2 * (∫ σ, f σ * output X Y b σ ∂ν.toMeasure) + e

variable {ν : ProbabilityMeasure Ω} {X u : ℝ} {Y L R : Ramp.Panel}
    {ρ : ProbabilityMeasure ι} {A : ι → Finset Site} {f : Ω → ℝ}

theorem capture {m : ℝ} {c : ι → ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hm : 4*u < |m|) (hf : Test f 1) (hc : ∀ i, 0 ≤ c i)
    (he : 16 * (∫ i, c i ∂ρ.toMeasure) ≤ u^2)
    (hh : ∀ i, ∃ g : Ω → ℝ, Test g 1 ∧ DependsOn g (A i : Set Site) ∧
      |m - ∫ σ, g σ * f σ ∂ν.toMeasure| ≤ 4 * Real.sqrt (c i))
    (ht : Transfers ν X Y ρ A (u^2) f) :
    ∃ r : Query Y, Test r 1 ∧ u^2 ≤ ∫ σ, f σ * output X Y r σ ∂ν.toMeasure := by
  choose g hg hd hv using hh
  choose q hq hw ha using fun i => value_signal hf (hg i) (hd i) hu hu' hm (hc i) (hv i)
  obtain ⟨r,hr,h⟩ := ht q hq hw
  refine ⟨r,hr,?_⟩
  have hi : (∫ i, 6*u^2 - 16*c i ∂ρ.toMeasure) ≤ ∫ i, value ν f (q i) ∂ρ.toMeasure :=
    integral_mono Integrable.of_finite Integrable.of_finite ha
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul (16 : ℝ),
    integral_const,probReal_univ,one_smul] at hi
  linarith only [he,hi,h,sq_nonneg u]

def Residue (ν : ProbabilityMeasure Ω) (X : ℝ) (L R : Ramp.Panel) (A : Finset Site) :=
  cmi (Ramp.White.H ν X) L.read (Ramp.truth A) R.read

theorem by_residue (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hc : ∀ i, 0 ≤ Residue ν X L R (A i))
    (he : 16 * (∫ i, Residue ν X L R (A i) ∂ρ.toMeasure) ≤ u^2)
    (hh : ∀ i (Z : Query R), Test Z 1 → ∃ g : Ω → ℝ, Test g 1 ∧
      DependsOn g (A i : Set Site) ∧ ∀ F : Query L, Test F 1 →
        |(∫ σ, output X R Z σ * output X L F σ ∂ν.toMeasure) -
          ∫ σ, g σ * output X L F σ ∂ν.toMeasure| ≤ 4 * Real.sqrt (Residue ν X L R (A i)))
    (ht : ∀ F : Query L, Test F 1 → Transfers ν X Y ρ A (u^2) (output X L F)) :
    Exposes ν X L R Y (4*u) (u^2) := by
  intro F hf Z hz hm
  refine capture hu hu' hm (Screen.test X hf) hc he ?_ (ht F hf)
  intro i
  obtain ⟨g,hg,hd,h⟩ := hh i Z hz
  exact ⟨g,hg,hd,h F hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
