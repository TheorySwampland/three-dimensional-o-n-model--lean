module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Inverse

/-! The moving coordinate change identifies the two bounded coefficient
ideals. The same specified multiplier is transported in either direction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Meet Series FormalMultilinearSeries
open scoped Topology

variable {ι X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter ι} {w : ι → ℝ} {φ : Family ι X E} {ψ : Family ι E X}
  {p q : Family ι E G} {f : Family ι E F} {A : Family ι E (F →L[ℝ] G)}

theorem bounded_congr {q : Family ι E G} (h : BoundedCoeff l p) (he : p =ᶠ[l] q) :
    BoundedCoeff l q := by
  intro i
  exact (h i).congr' (he.mono fun _ hs => congrFun hs i) EventuallyEq.rfl

theorem Factor.congr {p' : Family ι E G} {f' : Family ι E F} {A' : Family ι E (F →L[ℝ] G)}
    (h : Factor l w p f A) (hp : p =ᶠ[l] p') (hf : f =ᶠ[l] f') (ha : A =ᶠ[l] A') :
    Factor l w p' f' A' := by
  refine ⟨bounded_congr h.bounded ha, fun i N => ?_⟩
  obtain ⟨C, hC, he⟩ := h.coeff i N
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, hp, hf, ha] with t ht ht₁ ht₂ ht₃ x
  rw [← ht₁, productTerm]
  simpa only [productTerm, ht₂, ht₃] using ht x

namespace Series.Reversion

theorem swap (r : Reversion l φ ψ) : Reversion l ψ φ :=
  ⟨r.backward, r.forward, r.origin, r.center, r.right, r.left⟩

theorem recover (r : Reversion l φ ψ) (p : Family ι E G) :
    (fun s => ((p s).comp (φ s)).comp (ψ s)) =ᶠ[l] p := by
  filter_upwards [r.right] with s hs
  rw [comp_assoc, hs, comp_id]

theorem factor (r : Reversion l φ ψ)
    (hp : BoundedCoeff l p) (hf : BoundedCoeff l f)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 < w s) :
    Factor l w p f A ↔ Factor l w (fun s => (p s).comp (φ s))
      (fun s => (f s).comp (φ s)) (fun s => (A s).comp (φ s)) := by
  refine ⟨fun h => h.comp hp hf r.forward r.center hw hn, ?_⟩
  intro h
  exact (h.comp (bounded_comp r.forward hp) (bounded_comp r.forward hf)
    r.backward r.origin hw hn).congr (r.recover _) (r.recover _) (r.recover _)

theorem modulo (r : Reversion l φ ψ)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (hf : BoundedCoeff l f)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ s in l, 0 < w s) :
    Modulo l w f p q ↔ Modulo l w (fun s => (f s).comp (φ s))
      (fun s => (p s).comp (φ s)) (fun s => (q s).comp (φ s)) := by
  refine ⟨fun h => h.comp hp hq hf r.forward r.center hw hn, ?_⟩
  intro h
  have hpos := hn.mono fun _ hi => hi.le
  have he := h.comp (bounded_comp r.forward hp) (bounded_comp r.forward hq)
    (bounded_comp r.forward hf) r.backward r.origin hw hn
  obtain ⟨B, hB⟩ := factor_iff.mp ((Modulo.iff_multiple hpos).mp he)
  exact (Modulo.iff_multiple hpos).mpr (factor_iff.mpr
    ⟨B, hB.congr ((r.recover p).sub (r.recover q)) (r.recover f) EventuallyEq.rfl⟩)

end Series.Reversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
