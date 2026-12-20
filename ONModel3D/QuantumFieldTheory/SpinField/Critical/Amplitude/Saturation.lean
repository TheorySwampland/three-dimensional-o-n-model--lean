module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Domination

/-! The single-coordinate constraints for the translation average in
`continuity/resample.md`. Values outside a finite volume are unused in
the limit at a fixed site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

open Filter
open scoped Topology

def atSite (D : Finset Site) (x : Site) (t : ↥D → I) : ℝ :=
  if hx : x ∈ D then (t ⟨x,hx⟩).val else 0

theorem atSite_mem {x : Site} (hx : x ∈ D) (t : ↥D → I) :
    atSite D x t = (t ⟨x,hx⟩).val := dite_eq_left hx

theorem continuous_atSite (D : Finset Site) (x : Site) : Continuous (atSite D x) := by
  by_cases hx : x ∈ D
  · unfold atSite
    simp only [dite_eq_left hx]
    exact continuous_subtypeVal.comp (continuous_apply _)
  · unfold atSite
    simp only [dite_eq_right hx]
    exact continuous_const

theorem monotone_atSite (D : Finset Site) (x : Site) : Monotone (atSite D x) := by
  intro u v h
  by_cases hx : x ∈ D
  · rw [atSite_mem hx,atSite_mem hx]
    exact h _
  · simp [atSite,hx]

theorem atSite_bounds (D : Finset Site) (x : Site) (t : ↥D → I) :
    atSite D x t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ D
  · exact (atSite_mem hx t).symm ▸ (t ⟨x,hx⟩).property
  · simp [atSite,hx]

theorem atSite_window {x : Site} (hx : x ∈ D) (i : Fin N) (τ : SpinConfiguration N) :
    atSite D x (window D i τ) = (square i τ x).val := atSite_mem hx _

theorem atSite_read (hs : D ⊆ Λ) {x : Site} (hx : x ∈ D) :
    atSite D x ∘ read hs = atSite Λ x := by
  funext t
  rw [Function.comp_apply,atSite_mem hx,atSite_mem (hs hx)]
  rfl

def Saturated (i j : Fin N) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ x : Site, Tendsto (fun D : Finset Site =>
    ∫ τ, prediction β D (atSite D x) (pr i j τ) ∂ν.toMeasure) atTop
      (𝓝 (∫ τ, (square i τ x).val ∂ν.toMeasure))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
