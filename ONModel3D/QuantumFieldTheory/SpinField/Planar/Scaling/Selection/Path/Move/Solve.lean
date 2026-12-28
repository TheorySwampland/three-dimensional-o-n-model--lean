module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Output

/-! Identify a prescribed analytic period branch from the actual insertion equations. -/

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

variable {u : Family ι X X} {b : Family ι X F} {Y : V → E}

/-- Use a branch fixed independently of the visit. The branch identity is
only checked on the original analytic equation near the base point. -/
theorem solve (hW : AnalyticAt ℝ W o) (hj : fderiv ℝ W o = J.toContinuousLinearMap)
    (hA : AnalyticAt ℝ A v) (hY : AnalyticAt ℝ Y v) (he : Y v = o)
    (h : W ∘ Y =ᶠ[𝓝 v] A)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun i => origin (p i)) l (𝓝 o))
    (hv : Tendsto (fun i => origin (q i)) l (𝓝 v))
    (hw : PositiveScale l w) (h₀ : (fun i => origin (u i)) =O[l] w)
    (hr : Evaluates l w p W r) (hb : Evaluates l w q A b)
    (hh : Modulo l w u r b) {z : FormalMultilinearSeries ℝ V E}
    (hz : HasFPowerSeriesAt Y z v) :
    Modulo l w u p (atTable z v q) := by
  obtain ⟨g,hg,_,hi,_⟩ := inverse_field hW hj
  have he' : A v = W o := h.eq_of_nhds.symm.trans (congrArg W he)
  have hf : Y =ᶠ[𝓝 v] g ∘ A := by
    have ht := hY.continuousAt.tendsto
    rw [he] at ht
    filter_upwards [ht.eventually hi,h] with x hx hx'
    exact hx.symm.trans (congrArg g hx')
  exact recover hg hi (hz.congr hf) hW.continuousAt hA.continuousAt he'
    hp hq ho hv hw h₀ hr hb hh

variable [CompleteSpace G] {R R' K : Family ι X (X →L[ℝ] G)}
    {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)}

theorem period_of_branch (P : E →L[ℝ] (G →L[ℝ] G))
    (hW : AnalyticAt ℝ W o) (hj : fderiv ℝ W o = J.toContinuousLinearMap)
    (hA : AnalyticAt ℝ A v) (hY : AnalyticAt ℝ Y v) (he : Y v = o)
    (h : W ∘ Y =ᶠ[𝓝 v] A) (hm : HasFPowerSeriesAt (P ∘ Y) m v)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun i => origin (p i)) l (𝓝 o))
    (hv : Tendsto (fun i => origin (q i)) l (𝓝 v))
    (hw : PositiveScale l w) (h₀ : (fun i => origin (u i)) =O[l] w)
    (hr : Evaluates l w p W r) (hb : Evaluates l w q A b)
    (hh : Modulo l w u r b)
    (hR : BoundedCoeff l R) (hR' : BoundedCoeff l R') (hu : BoundedCoeff l u)
    (ht : Translates l w (fun i => origin (u i)) R R')
    (hk : Close l w K (transfer R' u ⋄ (identity ι X X + Secant.derivative u)))
    (hK : Close l w ((identity ι X G + read P p) ⋄ R) K) :
    Modulo l w u (R ⋄ (identity ι X X + Secant.derivative u))
      ((identity ι X G + atTable m v q) ⋄ R) := by
  obtain ⟨_,hz⟩ := hY
  have hs := solve hW hj hA hz.analyticAt he h hp hq ho hv hw h₀ hr hb hh hz
  have hm' := read_solution P hz hm hq hv hw hs
  exact period_replace ((periodic ht hR hR' hu h₀ hw hk).trans (hK.symm.modulo u)) hR hm'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
