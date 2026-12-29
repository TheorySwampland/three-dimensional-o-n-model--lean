module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Scale
import Mathlib.Tactic.Linarith

/-! # The column without a record in two steps

The first statement passes from bounded tests to information at a fixed
separation. The second one is the decay of correlations with a thin column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter
open UniqueCFT.Entropy.Sweep
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

/-- All bounded tests of the spins on P and on Q have covariance at most δ. -/
def Weak (P Q : Finset Site) (δ : ℝ) : Prop := ∀ f g : SpinConfiguration 2 → ℝ,
  Measurable f → Measurable g → DependsOn f (P : Set Site) → DependsOn g (Q : Set Site) →
    (∀ σ, f σ ∈ Set.Icc (0:ℝ) 1) → (∀ σ, g σ ∈ Set.Icc (0:ℝ) 1) →
      |(∫ σ, f σ * g σ ∂ν.toMeasure) - (∫ σ, f σ ∂ν.toMeasure) * ∫ σ, g σ ∂ν.toMeasure| ≤ δ

/-- For a bounded set and a set at a fixed fraction of the scale, small
covariances of all bounded tests give small information. -/
def Decouples : Prop := ∀ K s ε : ℝ, 0 < s → 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℝ in atTop,
  ∀ P Q : Finset Site, (∀ x ∈ P, ‖x‖ ≤ K*r) → (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) →
    Weak ν P Q δ → Layer.cmi ν ∅ P Q ≤ ε

/-- Bounded tests of a thin column have small covariance with all bounded
tests of far spins, uniformly in the frame. -/
def Faint : Prop := ∀ s δ : ℝ, 0 < s → 0 < δ → ∃ w : ℝ, 0 < w ∧ ∀ᶠ r : ℝ in atTop,
  ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ P Q : Finset Site, Flat P →
    (∀ x ∈ P, spot ω x ∈ Column w r) → (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) → Weak ν P Q δ

theorem thin {ν : ProbabilityMeasure (SpinConfiguration 2)} (h : Decouples ν) (hf : Faint ν) :
    Thin ν := by
  intro s ε hs hε
  obtain ⟨δ,hδ,h⟩ := h 5 s ε hs hε
  obtain ⟨w,hw,hf⟩ := hf s δ hs hδ
  refine ⟨min w 1,lt_min hw one_pos,?_⟩
  filter_upwards [h,hf,eventually_ge_atTop (1:ℝ)] with r hr hr' h₁
  intro ω hω P Q hP hc hd
  have h₀ : 0 ≤ r := zero_le_one.trans h₁
  refine hr P Q (fun x hx => ?_) hd (hr' ω hω P Q hP (fun x hx =>
    ⟨(hc x hx).1.trans (mul_le_mul_of_nonneg_right (min_le_left ..) h₀),(hc x hx).2⟩) hd)
  refine (bounded hω (hP x hx) (column_norm h₀ (min_le_right ..) (hc x hx))).trans ?_
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
