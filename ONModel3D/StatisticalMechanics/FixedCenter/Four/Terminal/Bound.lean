module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Integral
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial.Definition

/-! The single-edge Gaussian window bounds the full terminal exponential
moment, with the normalization of the original spin graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

theorem bound (h : Radial.Control G t m Δ i.1) :
    Integrable (moment G t i Δ) (G.law m Δ) ∧
    (∫ ω, moment G t i Δ ω ∂G.law m Δ) ≤
      Tilted.mass G t * ∫ x, Window.bound G.β x ∂Window.law G.β m Δ := by
  obtain ⟨hi, hu⟩ := Window.estimate_one G h.ht i.1 (scale_range i.2) h.size h.bound h.inserts
  obtain ⟨hm, he⟩ := expectation G t i h.size hi
  refine ⟨hm, ?_⟩
  rw [← he, Complex.norm_real, Real.norm_eq_abs] at hu
  exact (le_abs_self _).trans hu

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
