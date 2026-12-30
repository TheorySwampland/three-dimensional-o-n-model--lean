module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density
import Mathlib.Tactic.Linarith

/-! Submodularity of the report entropy on a thermal window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy

variable {ν : Channel.State} {U : Finset Site} {F G : Finset Entry}

theorem bounded (X : ℝ) (hν : ResamplesWindow β U ν) (hg : Inside U G) :
    Dual.Bounded (agrees G) base (Magnetic.law ν X G.toRight) := by
  intro F
  have hs : F ∩ G ⊆ G := inter_subset_right
  have h := score_density X hν (hg.mono hs) (sub_right hs)
  refine ⟨∫ p, score β ν X U (F ∩ G) p ∂Magnetic.law ν X G.toRight,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact h.bound u (agrees_uses.mp hu)

theorem submodular_on (hν : ResamplesWindow β U ν) (X : ℝ)
    (hf : Inside U F) (hg : Inside U G) :
    H ν X (F ∩ G) + H ν X (F ∪ G) ≤ H ν X F + H ν X G := by
  have hs := (independent_agrees (F ∪ G)).submodular (bounded X hν (hf.union hg)) F G
  have h₁ : F ⊆ F ∪ G := subset_union_left
  have h₂ : G ⊆ F ∪ G := subset_union_right
  have h₃ : F ∩ G ⊆ F ∪ G := inter_subset_left.trans h₁
  dsimp only at hs
  rw [cost_agrees ν X h₃,cost_agrees ν X (Subset.refl (F ∪ G)),
    cost_agrees ν X h₁,cost_agrees ν X h₂] at hs
  have he := sum_union_inter (s₁ := F) (s₂ := G) (f := charge ν X)
  unfold H
  linarith only [hs,he]

theorem submodular (hν : ResamplesWindow β U ν) (X : ℝ) :
    Submodular (localH ν X U) := by
  intro F G
  have hi : Magnetic.restrict U (F ∩ G) = Magnetic.restrict U F ∩ Magnetic.restrict U G := by
    ext i
    simp only [Magnetic.restrict,mem_filter,mem_inter]
    tauto
  have hu : Magnetic.restrict U (F ∪ G) = Magnetic.restrict U F ∪ Magnetic.restrict U G := by
    ext i
    simp only [Magnetic.restrict,mem_filter,mem_union]
    tauto
  simp only [localH,hi,hu]
  exact submodular_on hν X (inside_restrict U F) (inside_restrict U G)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
