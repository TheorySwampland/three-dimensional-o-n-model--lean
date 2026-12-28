module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Compose
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Solve the normalized analytic equation in the ideal of the actual moving letter displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι X E F G V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {w : ι → ℝ} {p : Family ι X E} {r : Family ι X F}
    {q : Family ι X V} {s : Family ι X G}
    {W : E → F} {A : V → F} {o : E} {v : V} {J : E ≃L[ℝ] F} [CompleteSpace E]

/-- The inverse is chosen at the stationary base, before any visits. -/
theorem inverse_field (h : AnalyticAt ℝ W o) (hj : fderiv ℝ W o = J.toContinuousLinearMap) :
    ∃ g : F → E, AnalyticAt ℝ g (W o) ∧ g (W o) = o ∧
      g ∘ W =ᶠ[𝓝 o] id ∧ W ∘ g =ᶠ[𝓝 (W o)] id := by
  have hd : HasStrictFDerivAt W J.toContinuousLinearMap o := hj ▸ h.hasStrictFDerivAt
  let P := hd.toOpenPartialHomeomorph W
  have hm : o ∈ P.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨P.symm,P.analyticAt_symm' hm h hj,P.left_inv hm,?_,?_⟩
  · filter_upwards [P.open_source.mem_nhds hm] with x hx
    exact P.left_inv hx
  · filter_upwards [P.open_target.mem_nhds (P.map_source hm)] with y hy
    exact P.right_inv hy

variable {u : Family ι X X} {b : Family ι X F}

/-- Invert an actual equation modulo the letter displacement. The unknown may
include the measured table as an unchanged first component. -/
theorem recover {g : F → E} {z : FormalMultilinearSeries ℝ V E}
    (hg : AnalyticAt ℝ g (W o)) (hi : g ∘ W =ᶠ[𝓝 o] id)
    (hz : HasFPowerSeriesAt (g ∘ A) z v)
    (hW : ContinuousAt W o) (hA : ContinuousAt A v) (he : A v = W o)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun i => origin (p i)) l (𝓝 o))
    (hv : Tendsto (fun i => origin (q i)) l (𝓝 v))
    (hw : PositiveScale l w) (h₀ : (fun i => origin (u i)) =O[l] w)
    (hr : Evaluates l w p W r) (hb : Evaluates l w q A b)
    (h : Modulo l w u r b) :
    Modulo l w u p (atTable z v q) := by
  obtain ⟨d,hd⟩ := hg
  have hd' : HasFPowerSeriesAt g d (A v) := he.symm ▸ hd
  have h₁ := hr.limit ho hw.zero hW
  have h₂ := hb.limit hv hw.zero hA
  have h₃ := hr.bind (Evaluates.field hd hr.bounded h₁ hw.zero) hp ho hw.zero hW hd.analyticAt
  have h₄ := hb.bind (Evaluates.field hd' hb.bounded h₂ hw.zero) hq hv hw.zero hA hd'.analyticAt
  have h₅ := h₃.close (Evaluates.self hp) hp ho hw hi
  have h₆ := h₄.close (Evaluates.field hz hq hv hw.zero) hq hv hw EventuallyEq.rfl
  rw [he] at h₂ h₆
  exact ((h₅.symm.modulo u).trans
    (substitute_modulo hd hr.bounded hb.bounded h₂ hw h₀ h)).trans (h₆.modulo u)

/-- The same analytic solution and the same Taylor series work on every
visit with an equation in the displacement ideal. -/
theorem implicit_field (hW : AnalyticAt ℝ W o)
    (hj : fderiv ℝ W o = J.toContinuousLinearMap) (hA : AnalyticAt ℝ A v) (he : A v = W o) :
    ∃ (f : V → E) (z : FormalMultilinearSeries ℝ V E),
      HasFPowerSeriesAt f z v ∧ f v = o ∧ (W ∘ f =ᶠ[𝓝 v] A) ∧
      ∀ (l : Filter ι) (w : ι → ℝ) (p : Family ι X E) (q : Family ι X V)
        (u : Family ι X X) (r b : Family ι X F),
        BoundedCoeff l p → BoundedCoeff l q →
        Tendsto (fun i => origin (p i)) l (𝓝 o) →
        Tendsto (fun i => origin (q i)) l (𝓝 v) →
        PositiveScale l w → (fun i => origin (u i)) =O[l] w →
        Evaluates l w p W r → Evaluates l w q A b → Modulo l w u r b →
        Modulo l w u p (atTable z v q) := by
  obtain ⟨g,hg,ho,h₁,h₂⟩ := inverse_field hW hj
  have hg' : AnalyticAt ℝ g (A v) := he.symm ▸ hg
  obtain ⟨z,hz⟩ := hg'.comp hA
  refine ⟨g ∘ A,z,hz,by rw [Function.comp_apply,he,ho],?_,?_⟩
  · rw [← he] at h₂
    exact h₂.comp_tendsto hA.continuousAt
  intro l w p q u r b
  exact recover hg h₁ hz hW.continuousAt hA.continuousAt he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
