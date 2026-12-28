module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

/-! A common logarithm for a family of finite scalar partition functions.
The branch is analytic throughout the chosen parameter region, has a
volume bound, and returns the real pressure at all real activities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm

open Finset
open scoped Classical

variable {I : Type*} {G : Gas I} {s : Finset I}

theorem at_zero (G : Gas I) (rank : I → ℕ) (s : Finset I) :
    value G rank (fun _ => 0) s = 0 := by
  have he (t : Finset I) : G.partition (fun _ => (0:ℂ)) t = 1 := by
    induction t using Finset.induction_on with
    | empty => exact G.empty _
    | @insert i t hi ih => rw [G.insert_eq _ hi, ih, zero_mul, add_zero]
  simp [value,ratio,he]

theorem branch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {a : E → I → ℂ} {w : I → ℝ}
    (h : ∀ x ∈ U, G.Small (a x) w s)
    (ha : ∀ i ∈ s, AnalyticOnNhd ℂ (fun x => a x i) U) :
    ∃ L : E → ℂ, AnalyticOnNhd ℂ L U ∧
      (∀ x ∈ U, Complex.exp (L x) = G.partition (a x) s ∧
        ‖L x‖ ≤ 3/2 * ∑ i ∈ s, w i) ∧
      (∀ x ∈ U, ∀ b : I → ℝ, a x = (fun i => (b i : ℂ)) → L x = (G.pressure b s : ℂ)) ∧
      (∀ x, a x = 0 → L x = 0) := by
  obtain ⟨rank,hr⟩ := enumerate s
  refine ⟨fun x => value G rank (a x) s,
    fun x hx => analytic rank (h x hx) (fun i hi => ha i hi x hx),
    fun x hx => ⟨exponential hr (h x hx), bound rank (h x hx)⟩,?_,?_⟩
  · intro x hx b hb
    have hs : G.Small b w s := (h x hx).mono (fun i _ => by rw [hb]; simp)
    dsimp only
    rw [hb]
    exact agreement hr hs
  · intro x hx
    dsimp only
    rw [hx]
    exact at_zero G rank s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Logarithm
