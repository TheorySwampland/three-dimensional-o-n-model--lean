module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ratio of the wired responses cancels the two first
harmonics in every admissible reference. A signed permutation
symmetry suffices also for the difference of the readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
local notation "Ω" => SpinConfiguration 2

structure VectorTest (A : Finset Site) (F : Fin 2 → Ω → ℝ) : Prop extends Colors F where
  continuous : ∀ i, Continuous (F i)
  support : ∀ i, DependsOn (F i) (A : Set Site)

def residual (F G : Fin 2 → Ω → ℝ) (l : ℝ) (i : Fin 2) (σ : Ω) := F i σ - l * G i σ

def response (β : ℝ) (D : Finset Site) (F : Fin 2 → Ω → ℝ) := first β D (F 0) 0

def ratio (β : ℝ) (D : Finset Site) (F G : Fin 2 → Ω → ℝ) :=
  response β D F / response β D G

variable {β : ℝ} {μ : ProbabilityMeasure Ω} {A D : Finset Site}
    {F G : Fin 2 → Ω → ℝ}

theorem VectorTest.sub (hf : VectorTest A F) (hg : VectorTest A G) (l : ℝ) :
    VectorTest A (residual F G l) where
  continuous i := (hf.continuous i).sub (continuous_const.mul (hg.continuous i))
  support i := by
    intro σ τ he
    simp only [residual,hf.support i he,hg.support i he]
  flip i j σ := by
    simp only [residual,hf.flip,hg.flip]
    split <;> ring
  swap i j σ := by simp only [residual,hf.swap,hg.swap]

theorem VectorTest.response_sub (hf : VectorTest A F) (hg : VectorTest A G)
    (hμ : ResamplesWindow β A μ) (hA : A ⊆ D) (l : ℝ) :
    response β D (residual F G l) = response β D F - l * response β D G := by
  have hr := hf.sub hg l
  have hw := (continuous_wire β μ D A 0).comp (continuous_read A)
  simp only [response,first_on hμ hA (hr.continuous 0) (hr.support 0),
    first_on hμ hA (hf.continuous 0) (hf.support 0),
    first_on hμ hA (hg.continuous 0) (hg.support 0)]
  have hi := ((hf.continuous 0).mul hw).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  have hj := ((hg.continuous 0).mul hw).integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  simp only [residual,sub_mul,mul_assoc]
  erw [integral_sub hi (hj.const_mul l),integral_const_mul]
  rfl

theorem cancel (hf : VectorTest A F) (hg : VectorTest A G)
    (hμ : ResamplesWindow β A μ) (hi : Angle.Invariant β μ A) (hA : A ⊆ D)
    (hp : response β D G ≠ 0) (j : Fin 2) (v : Fin 2 → ℝ) :
    linear β μ D (residual F G (ratio β D F G) j) v = 0 := by
  have hr := hf.sub hg (ratio β D F G)
  rw [hr.toColors.linear hμ hi D hr.continuous hr.support]
  change response β D (residual F G (ratio β D F G)) * v j = 0
  rw [hf.response_sub hg hμ hA,ratio,div_mul_cancel₀ _ hp,sub_self,zero_mul]

theorem VectorTest.reading {U : Finset Site} (hU : U ⊆ A) (a : ℝ) :
    VectorTest A (fun i σ => reading U a σ i) where
  toColors := Colors.of_covariant (covariant_reading U a)
  continuous i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_reading U a)
  support i := by
    intro σ τ h
    exact congrArg (fun x : SpinSpace 2 => x i) (reading_congr (fun y hy => h y (hU hy)) a)

theorem response_reading (β : ℝ) (D U : Finset Site) (a : ℝ) :
    response β D (fun i σ => reading U a σ i) = alignedMean β D (reading U a) := by
  exact (entry_eq β D (continuous_reading U a) (covariant_reading U a) 0 0).trans
    (ite_eq_left rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
