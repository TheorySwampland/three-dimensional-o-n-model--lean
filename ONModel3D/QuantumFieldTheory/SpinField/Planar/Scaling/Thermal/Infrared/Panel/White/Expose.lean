module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A failure of a bounded approximation exposes a residual on
the same noisy side. A test on the next strip then improves the
quadratic score without reading the opposite side. -/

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

open Screen (output ByPanel)

def Exposes (ν : ProbabilityMeasure Ω) (X : ℝ) (L R Y : Ramp.Panel) (δ t : ℝ) : Prop :=
  ∀ F : Query L, Test F 1 → ∀ Z : Query R, Test Z 1 →
    δ < |∫ σ, output X R Z σ * output X L F σ ∂ν.toMeasure| →
      ∃ r : Query Y, Test r 1 ∧
        t ≤ ∫ σ, output X L F σ * output X Y r σ ∂ν.toMeasure

variable {A B L R W Y : Ramp.Panel} {ν : ProbabilityMeasure Ω} {X t δ ε : ℝ}

theorem residual (X : ℝ) (hl : Part L W) (ha : Part A W)
    {F : Query L} {q : Query A} (hf : Test F 1) (hq : Test q 1) :
    ∃ G : Query W, Test G 1 ∧ ∀ σ,
      output X W G σ = (output X L F σ - output X A q σ) / 2 := by
  obtain ⟨U,hu,hu'⟩ := hl.lift X hf
  obtain ⟨V,hv,hv'⟩ := ha.lift X hq
  refine ⟨fun z => (U z - V z)/2, ⟨(hu.1.sub hv.1).div_const _, fun z => ?_⟩, fun σ => ?_⟩
  · exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (hu.2 z), abs_le.mp (hv.2 z)])
  · rw [← hu',← hv']
    let P := Gaussian.law (Coord W)
    have h₁ : Test (fun z => U (z + vector X W σ)) 1 :=
      hu.comp (measurable_id.add measurable_const)
    have h₂ : Test (fun z => V (z + vector X W σ)) 1 :=
      hv.comp (measurable_id.add measurable_const)
    unfold output Gaussian.smooth
    rw [integral_div,integral_sub (h₁.integrable P) (h₂.integrable P)]

theorem improve (hl : Part L W) (ha : Part A W) (hd : Disjoint A.support B.support)
    (hu : Part A Y) (hv : Part B Y) (ht : 0 ≤ t)
    (hh : Exposes ν X W R B δ t) (he : 2 * δ ≤ ε)
    {F : Query L} {q : Query A} {Z : Query R} (hf : Test F 1) (hq : Test q 1) (hz : Test Z 1)
    (hfail : ε <
      |(∫ σ, output X R Z σ * output X L F σ ∂ν.toMeasure) -
        ∫ σ, output X R Z σ * output X A q σ ∂ν.toMeasure|) :
    ∃ q' : Query Y, Test q' 1 ∧
      (∫ σ, score X A (output X L F) q σ ∂ν.toMeasure) + t^2 ≤
        ∫ σ, score X Y (output X L F) q' σ ∂ν.toMeasure := by
  obtain ⟨G,hG,hg⟩ := residual X hl ha hf hq
  have h₁ := (Screen.test X hz).mul (Screen.test X hf)
  have h₂ := (Screen.test X hz).mul (Screen.test X hq)
  obtain ⟨r,hr,h⟩ := hh _ hG _ hz (by
    simp only [hg,← mul_div_assoc,mul_sub]
    rw [integral_div, integral_sub (h₁.integrable _) (h₂.integrable _),abs_div,
      abs_of_pos (by norm_num : 0 < (2:ℝ)),lt_div_iff₀ (by norm_num : 0 < (2:ℝ))]
    linarith only [he,hfail])
  apply grow hd hu hv (Screen.test X hf) hq hr ht
  simp only [hg,div_mul_eq_mul_div] at h
  rw [integral_div] at h
  linarith only [ht,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
