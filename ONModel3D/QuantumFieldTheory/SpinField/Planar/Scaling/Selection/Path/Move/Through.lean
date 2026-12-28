module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Reversion

/-! Translate a table after changing to the measured magnetic column.
Only the target inverse is used. At the source point one directly
evaluates the composite series at the shifted letter, avoiding any
independent regularity assumption on the family of inverses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c d : Family ι X V} {f g : Family ι F V} {ψ : Family ι F X}

theorem Translates.through (h : Translates l a x p q)
    (P : E →L[ℝ] F) (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hr : Reversion l (column P q) ψ) (ha : PositiveScale l a) (hx : x =O[l] a)
    (he : Translates l a x c d) (hc : BoundedCoeff l c) (hd : BoundedCoeff l d)
    (hf : BoundedCoeff l f) (hg : BoundedCoeff l g)
    (hc' : ∀ᶠ i in l, (f i).comp (column P p i) = c i)
    (hd' : ∀ᶠ i in l, (g i).comp (column P q i) = d i) :
    Translates l a (offset P p q) f g := by
  have hd₀ := h.offset_bound P hp ha.zero hx
  have hx₀ := hx.trans_tendsto ha.zero
  refine Translates.of_evaluation hf hg ha (hd₀.trans_tendsto ha.zero) ?_
  intro z hz
  let t := (Prod.fst : ι × F → ι)
  have ht : Tendsto t (l ×ˢ ⊤) l := tendsto_fst
  let test := fun _ : ℕ => z
  let y := values (ψ ∘ t) test
  let x' := (fun _ : ℕ => x ∘ t) + y
  let v := (fun _ : ℕ => offset P p q ∘ t) + test
  have htest : ∀ᶠ m in atTop, test m =O[l ×ˢ ⊤] (a ∘ t) :=
    Eventually.of_forall fun _ => hz
  have h₀ : (fun i => Path.origin ((ψ ∘ t) i)) =O[l ×ˢ ⊤] (a ∘ t) := by
    simp only [Path.origin, Function.comp_apply, hr.origin, _root_.zero_apply]
    exact isBigO_zero _ _
  have hy : ∀ᶠ m in atTop, y m =O[l ×ˢ ⊤] (a ∘ t) :=
    values_bound (bounded_reindex hr.backward ht) (ha.zero.comp ht) h₀ htest
  have hx' : ∀ᶠ m in atTop, x' m =O[l ×ˢ ⊤] (a ∘ t) :=
    hy.mono fun _ hi => (hx.comp_tendsto ht).add hi
  have hv : ∀ᶠ m in atTop, v m =O[l ×ˢ ⊤] (a ∘ t) :=
    htest.mono fun _ hi => (hd₀.comp_tendsto ht).add hi
  have h₁ := comp_values hr.forward hg hr.center hd' ha.zero ht hy
  have h₂ := he.values_at hc hd ha.zero hx₀ ht hy
  have h₃ := comp_values (column_bound P hp) hf (fun _ => centered_zero _)
    hc' ha.zero ht hx'
  have h₄ := h.column_values P hp hq ha.zero hx₀ ht hy
  have hi := inverse_values hr ha.zero ht htest
  have hm : Agree (l ×ˢ ⊤) (a ∘ t) (values (column P p ∘ t) x') v :=
    h₄.symm.trans ((Agree.refl _).add hi)
  have hh := hm.values_left (bounded_reindex hf ht) (ha.zero.comp ht) (hm.bound hv) hv
  have hz' := hi.symm.values_left (bounded_reindex hg ht) (ha.zero.comp ht)
    htest (hi.bound htest)
  exact (((hz'.trans h₁).trans h₂).trans h₃.symm).trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
