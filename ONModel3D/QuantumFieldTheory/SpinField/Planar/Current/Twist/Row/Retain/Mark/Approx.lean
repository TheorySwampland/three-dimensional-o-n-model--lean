module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Definition

/-! Changing only the exterior labels preserves the local comparison
at its original tolerance. Decreasing radii preserves each upper
comparison, including all the allowed source words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark

open MeasureTheory NonGaussian Bridge Bridge.Arm
open Relative.Weak (State)
open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q r : I → ℝ} {P f : Site → I} {Z : Finset Site} {δ : ℝ}

theorem strong_approx (g : Bridge.Graph I E) (he : ∀ z ∈ Z, f z = P z)
    (h : Weak.Strong ν (State.ofGraph g q P) Z δ) :
    Weak.Strong ν (State.ofGraph g q f) Z δ := by
  refine ⟨fun x hx y hy => ?_, fun x hx y hy z hz => ?_, ?_⟩
  · rw [pair_eq g q (he x hx) (he y hy)]
    exact h.pair x hx y hy
  · rw [visit_eq g q (he x hx) (he y hy) (he z hz)]
    exact h.visit x hx y hy z hz
  intro X Y hn hs x hx y hy
  rw [source_eq g q he hs hx hy]
  exact h.source X Y hn hs x hx y hy

theorem interior_approx (g : Bridge.Graph I E) (he : ∀ z ∈ Z, f z = P z)
    (h : Weak.Interior ν (State.ofGraph g q P) Z δ) :
    Weak.Interior ν (State.ofGraph g q f) Z δ := by
  refine ⟨strong_approx g he h.toStrong, ?_⟩
  intro x hx y hy
  rw [pair_eq g q (he x hx) (he y hy)]
  exact h.lower x hx y hy

variable {g : Bridge.Graph I E}

theorem weaken_approx (h : Weak.Strong ν (State.ofGraph g q P) Z δ) (hr : r ≤ q) :
    Weak.Strong ν (State.ofGraph g r P) Z δ :=
  ⟨fun x hx y hy => (reading_mono g hr P _).trans (h.pair x hx y hy),
    fun x hx u hu v hv => (reading_mono g hr P _).trans (h.visit x hx u hu v hv),
    fun X Y hn hs u hu v hv => (reading_mono g hr P _).trans (h.source X Y hn hs u hu v hv)⟩

theorem interior_of_lower (h : Weak.Strong ν (State.ofGraph g q P) Z δ)
    (hc : ∀ x ∈ Z, q (P x) = 1)
    (hl : ∀ x ∈ Z, ∀ y ∈ Z, twoPoint ν (x-y)/2 ≤ response g q (P x) (P y)) :
    Weak.Interior ν (State.ofGraph g q P) Z δ := by
  refine ⟨h, ?_⟩
  intro x hx y hy
  have hxy := hl x hx y hy
  rw [response, hc x hx, hc y hy, Real.sqrt_one, one_mul, one_mul] at hxy
  simpa only [State.pair, State.ofGraph, map_div, relabel_evaluation] using hxy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark
