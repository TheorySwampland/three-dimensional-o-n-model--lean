module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Column

/-! The time step itself changes base. First compare the two source
points, then the two displaced points, and only then subtract. Each
time step may have its own speed and cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u v : Family ι X X} {c d : Family ι X F} {w w' : ι → ℝ}

theorem Translates.displacement (h : Translates l a x p q)
    (P : E →L[ℝ] F) (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hu : BoundedCoeff l u) (hv : BoundedCoeff l v) (hg : Translates l a x u v)
    (hc : BoundedCoeff l c) (hd : BoundedCoeff l d)
    (h₀ : Secant.Step l w (column P p) u c)
    (h₁ : Secant.Step l w' (column P q) v d)
    (ho : (fun i => Path.origin (u i)) =O[l] w) (ho' : (fun i => Path.origin (v i)) =O[l] w')
    (hw : PositiveScale l w) (hw' : PositiveScale l w') (ha : PositiveScale l a)
    (hw₀ : w =O[l] a) (hw₁ : w' =O[l] a) (hx : x =O[l] a) :
    Translates l a x c d := by
  have hx₀ := hx.trans_tendsto ha.zero
  refine Translates.of_evaluation hc hd ha hx₀ ?_
  intro y hy
  let t := (Prod.fst : ι × X → ι)
  have ht : Tendsto t (l ×ˢ ⊤) l := tendsto_fst
  have ht₀ := ha.zero.comp ht
  let e := fun _ : ℕ => x ∘ t
  let Y := fun _ : ℕ => y
  let X₀ := e + Y
  let Z := Y + values (v ∘ t) Y
  let Z₀ := X₀ + values (u ∘ t) X₀
  have hX := hx.comp_tendsto ht
  have hy' : ∀ᶠ m in atTop, Y m =O[l ×ˢ ⊤] (a ∘ t) :=
    Eventually.of_forall fun _ => hy
  have hx' : ∀ᶠ m in atTop, X₀ m =O[l ×ˢ ⊤] (a ∘ t) :=
    hy'.mono fun _ hi => hX.add hi
  have hv' := values_bound (bounded_reindex hv ht) ht₀
    ((ho'.trans hw₁).comp_tendsto ht) hy'
  have hz : ∀ᶠ m in atTop, Z m =O[l ×ˢ ⊤] (a ∘ t) :=
    (hy'.and hv').mono fun _ hi => hi.1.add hi.2
  have hz' : ∀ᶠ m in atTop, (e + Z) m =O[l ×ˢ ⊤] (a ∘ t) :=
    hz.mono fun _ hi => hX.add hi
  have he : Agree (l ×ˢ ⊤) (a ∘ t) (e + Z) Z₀ := by
    have h' := (Agree.refl X₀).add (hg.values_at hu hv ha.zero hx₀ ht hy')
    simpa only [Z, Z₀, X₀, e, add_assoc] using h'
  have h₂ := h.column_values P hp hq ha.zero hx₀ ht hy'
  have h₃ := h.column_values P hp hq ha.zero hx₀ ht hz
  have h₄ := step_values h₀ (column_bound P hp) hu ho hw ht ht₀ (hw₀.comp_tendsto ht) hx'
  have h₅ := step_values h₁ (column_bound P hq) hv ho' hw' ht ht₀ (hw₁.comp_tendsto ht) hy'
  have h₆ := he.values_left (bounded_reindex (column_bound P hp) ht) ht₀ hz'
    (he.symm.bound hz')
  have hi := ((Agree.refl (fun _ : ℕ => offset P p q ∘ t)).add h₅).trans
    ((h₃.trans h₆).trans h₄.symm)
  have hj := hi.sub h₂
  simp only [X₀, e, ← add_assoc, add_sub_cancel_left] at hj
  exact hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
