module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Implicit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Period
import Mathlib.Analysis.Analytic.Linear

/-! Project the analytic solution of the normalized system to the actual one-period response. -/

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

omit [CompleteSpace E] in
theorem read_modulo {p' : Family ι X E} {u : Family ι X X}
    (L : E →L[ℝ] G) (hw : PositiveScale l w) (h : Modulo l w u p p') :
    Modulo l w u (read L p) (read L p') := by
  have hn := hw.pos.mono fun _ h => h.le
  obtain ⟨K,hK⟩ := factor_iff.mp ((Modulo.iff_multiple hn).mp h)
  exact (Modulo.iff_multiple hn).mpr (factor_iff.mpr ⟨_,factor_read L hK hn⟩)

variable [CompleteSpace G]

theorem read_solution {f : V → E} {z : FormalMultilinearSeries ℝ V E}
    {g : FormalMultilinearSeries ℝ V G} {u : Family ι X X}
    (L : E →L[ℝ] G) (hf : HasFPowerSeriesAt f z v)
    (hg : HasFPowerSeriesAt (L ∘ f) g v) (hq : BoundedCoeff l q)
    (hv : Tendsto (fun i => origin (q i)) l (𝓝 v)) (hw : PositiveScale l w)
    (h : Modulo l w u p (atTable z v q)) :
    Modulo l w u (read L p) (atTable g v q) := by
  have hh := Evaluates.field hf hq hv hw.zero
  have he := hh.bind (Evaluates.linear L hh.bounded) hq hv hw.zero
    hf.analyticAt.continuousAt (L.analyticAt _)
  have ht := he.close (Evaluates.field hg hq hv hw.zero) hq hv hw EventuallyEq.rfl
  exact (read_modulo L hw h).trans (ht.modulo u)

/-- Read the period defect from the normalized equation. The full response to
the step is measured before the recentering is removed. -/
theorem period_field (P : E →L[ℝ] (G →L[ℝ] G)) (hW : AnalyticAt ℝ W o)
    (hj : fderiv ℝ W o = J.toContinuousLinearMap) (hA : AnalyticAt ℝ A v) (he : A v = W o) :
    ∃ (M : V → G →L[ℝ] G) (m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)),
      HasFPowerSeriesAt M m v ∧ M v = P o ∧
      ∀ (l : Filter ι) (w : ι → ℝ) (p : Family ι X E) (q : Family ι X V)
        (u : Family ι X X) (r b : Family ι X F) (R R' K : Family ι X (X →L[ℝ] G)),
        BoundedCoeff l p → BoundedCoeff l q →
        Tendsto (fun i => origin (p i)) l (𝓝 o) →
        Tendsto (fun i => origin (q i)) l (𝓝 v) →
        PositiveScale l w → (fun i => origin (u i)) =O[l] w →
        Evaluates l w p W r → Evaluates l w q A b → Modulo l w u r b →
        BoundedCoeff l R → BoundedCoeff l R' → BoundedCoeff l u →
        Translates l w (fun i => origin (u i)) R R' →
        Close l w K (transfer R' u ⋄ (identity ι X X + Secant.derivative u)) →
        Close l w ((identity ι X G + read P p) ⋄ R) K →
        Modulo l w u (R ⋄ (identity ι X X + Secant.derivative u))
          ((identity ι X G + atTable m v q) ⋄ R) := by
  obtain ⟨f,z,hf,ho,_,hs⟩ := implicit_field (ι := ι) (X := X) hW hj hA he
  obtain ⟨m,hm⟩ := (P.analyticAt _).comp hf.analyticAt
  refine ⟨P ∘ f,m,hm,by rw [Function.comp_apply,ho],?_⟩
  intro l w p q u r b R R' K hp hq hp₀ hq₀ hw hu₀ hr hb h hR hR' hu ht hk hK
  have hv := hs l w p q u r b hp hq hp₀ hq₀ hw hu₀ hr hb h
  have hi := read_solution P hf hm hq hq₀ hw hv
  have h₁ := periodic ht hR hR' hu hu₀ hw hk
  exact period_replace (h₁.trans (hK.symm.modulo u)) hR hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
