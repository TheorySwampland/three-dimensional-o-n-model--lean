module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Modulo

/-! The speed congruence and its drift ideal are stable under centered
formal substitution. No analyticity is assumed of the moving series. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Meet
open scoped Topology

variable {ι X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter ι} {w : ι → ℝ} {v : Family ι X E}
  {p q : Family ι E G} {f : Family ι E F} {A : Family ι E (F →L[ℝ] G)}

theorem Close.comp (h : Close l w p q) (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hv : BoundedCoeff l v) (h₀ : ∀ s, v s 0 = 0)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 < w s) :
    Close l w (fun s => (p s).comp (v s)) (fun s => (q s).comp (v s)) := by
  apply Close.of_evaluation hw hn
  intro y hy m N
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have hs : Small (l ×ˢ ⊤) y (w ∘ Prod.fst) :=
    ⟨hy, hw.comp ht, ht.eventually (hn.mono fun _ h => h.le)⟩
  have hv' := Residue.Restriction.bounded_change hv ht
  have h₀' : ∀ z : ι × X, (v ∘ Prod.fst) z 0 = 0 := fun z => h₀ z.1
  have hp' := hv'.compose (Residue.Restriction.bounded_change hp ht) h₀' hy m
  have hq' := hv'.compose (Residue.Restriction.bounded_change hq ht) h₀' hy m
  have he := h.evaluate ht (hv'.centered h₀' hy m) m N
  refine (((he.trans (hs.speed_power m N)).sub (hp'.trans (hs.power m N))).add
    (hq'.trans (hs.power m N))).congr_left fun z => ?_
  rw [sub_sub_sub_cancel_left, sub_add_sub_cancel]
  rfl

theorem _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Factor.comp
    (h : Factor l w p f A) (hp : BoundedCoeff l p) (hf : BoundedCoeff l f)
    (hv : BoundedCoeff l v) (h₀ : ∀ s, v s 0 = 0)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 < w s) :
    Factor l w (fun s => (p s).comp (v s)) (fun s => (f s).comp (v s))
      (fun s => (A s).comp (v s)) := by
  have hpos := hn.mono fun _ hs => hs.le
  have ha : BoundedCoeff l (apply A f) :=
    bounded (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) h.bounded hf
  have he := ((factor_iff_close hpos).mp h).2.comp hp ha hv h₀ hw hn
  exact (factor_iff_close hpos).mpr ⟨bounded_comp hv h.bounded,
    he.trans (Close.of_diag (apply_comp A f h₀))⟩

theorem Modulo.comp (h : Modulo l w f p q) (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hf : BoundedCoeff l f) (hv : BoundedCoeff l v) (h₀ : ∀ s, v s 0 = 0)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 < w s) :
    Modulo l w (fun s => (f s).comp (v s)) (fun s => (p s).comp (v s))
      (fun s => (q s).comp (v s)) := by
  have hpos := hn.mono fun _ hs => hs.le
  obtain ⟨A, hA⟩ := factor_iff.mp ((iff_multiple hpos).mp h)
  have he := hA.comp (bounded_sub hp hq) hf hv h₀ hw hn
  have hsub : (fun s => ((p-q) s).comp (v s)) =
      (fun s => (p s).comp (v s)) - (fun s => (q s).comp (v s)) := by
    funext s i
    ext z
    simp only [FormalMultilinearSeries.comp, _root_.sum_apply, Pi.sub_apply,
      FormalMultilinearSeries.compAlongComposition_apply, FormalMultilinearSeries.sub_apply,
      _root_.sub_apply, Finset.sum_sub_distrib]
  rw [hsub] at he
  exact (iff_multiple hpos).mpr (factor_iff.mpr ⟨_, he⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
