module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Record

/-! Move the period equation and the integrated response from a magnetic table
to its correction by a bounded multiple of the letter drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology

variable {X V G D Y U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {l : Filter ℕ} {w : ℕ → ℝ} {o : V}
    {p : Family ℕ X V} {u : Family ℕ X X}
    {B : Family ℕ X (X →L[ℝ] V)} {R : Family ℕ X (X →L[ℝ] G)}

theorem adjust_modulo (p : Family ℕ X V) (u : Family ℕ X X) (hB : BoundedCoeff l B) :
    Modulo l w u (adjust p B u) p := by
  rw [Modulo, adjust, add_sub_cancel_left]
  exact ⟨B,hB,Close.refl _⟩

theorem adjust_evaluation [CompleteSpace Y] {A : V → Y} {K : Family ℕ X Y}
    (hw : PositiveScale l w) (hp : BoundedCoeff l p)
    (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hu : BoundedCoeff l u) (hd : (fun n => origin (u n)) =O[l] w)
    (hB : BoundedCoeff l B) (hA : AnalyticAt ℝ A o) (hK : Evaluates l w p A K) :
    ∃ K' : Family ℕ X Y, Evaluates l w (adjust p B u) A K' ∧ Modulo l w u K K' := by
  obtain ⟨t,ht⟩ := hA
  have hm := adjust_modulo (w := w) p u hB
  have hq := adjust_bounded hp hB hu
  have hq₀ : Tendsto (fun n => origin (adjust p B u n)) l (𝓝 o) := by
    simpa only [sub_add_cancel,zero_add] using!
      (hm.origin_limit (hw.pos.mono fun _ h => h.le) hw.zero (hd.trans_tendsto hw.zero)).add ho
  have he := hK.close (Evaluates.field ht hp ho hw.zero) hp ho hw EventuallyEq.rfl
  exact ⟨_,Evaluates.field ht hq hq₀ hw.zero,
    (he.modulo u).trans (substitute_modulo ht hq hp ho hw hd hm).symm⟩

/-- Only the right hand side reads the corrected table. The measured rows
and their exact step comparison remain unchanged. -/
theorem corrected_sample [CompleteSpace Y] {e : Chart.Equation o G D Y}
    (hw : PositiveScale l w) (hp : BoundedCoeff l p)
    (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hu : BoundedCoeff l u) (hd : (fun n => origin (u n)) =O[l] w)
    (hB : BoundedCoeff l B) (s : e.Sample l w p u R) :
    Nonempty (e.Sample l w (adjust p B u) u R) := by
  obtain ⟨K,hK,he⟩ := adjust_evaluation hw hp ho hu hd hB e.data s.data
  exact ⟨⟨s.rows,s.lhs,K,s.bounded,s.initial,s.system,hK,s.residual.trans he,s.insertion⟩⟩

/-- The signed multiplier includes the response matrix. Its derivative
is paid for by the letter drift, even without analyticity of the multiplier. -/
theorem corrected_insertion [CompleteSpace U] {A : V → G →L[ℝ] U}
    {K : Family ℕ X (G →L[ℝ] U)} (L : V →L[ℝ] U)
    (hw : PositiveScale l w) (hp : BoundedCoeff l p)
    (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hu : BoundedCoeff l u) (hd : (fun n => origin (u n)) =O[l] w)
    (hR : BoundedCoeff l R) (hB : BoundedCoeff l B)
    (hA : AnalyticAt ℝ A o) (hK : Evaluates l w p A K)
    (hr : Modulo l w u (derivative (Move.read L p) + (fixed X L ⋄ B) ⋄ derivative u) (K ⋄ R)) :
    ∃ K' : Family ℕ X (G →L[ℝ] U), Evaluates l w (adjust p B u) A K' ∧
      Modulo l w u (derivative (Move.read L (adjust p B u))) (K' ⋄ R) := by
  obtain ⟨K',hK',he⟩ := adjust_evaluation hw hp ho hu hd hB hA hK
  have hf := adjust_factor (p := p) (u := u) hB hw
  exact ⟨K',hK',(corrected_response L (adjust_bounded hp hB hu) hp hu hw hf hr).trans
    (he.before hR)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
