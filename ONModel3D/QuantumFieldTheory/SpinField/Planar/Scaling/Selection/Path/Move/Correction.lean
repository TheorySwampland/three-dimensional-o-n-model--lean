module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Estimate

/-! Translate the corrected table and take the increment in the
measured column. Both changes of base use the genuine origins. The
time step is then chosen before differentiating the translated field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : Family ι X X} {A B : Family ι X (X →L[ℝ] E)} {r s : Family ι X E}

theorem Translates.correct (hp : BoundedCoeff l p) (hq : BoundedCoeff l q)
    (hh : Translates l a x p q) (hu : BoundedCoeff l u) (hv : BoundedCoeff l v)
    (hg : Translates l a x u v) (hA : Translates l a x A B)
    (hr : BoundedCoeff l r) (hs : BoundedCoeff l s)
    (hf : Factor l a (r-p) u A) (hf' : Factor l a (s-q) v B)
    (ha : PositiveScale l a) (hx : x =O[l] a) :
    Translates l a x r s := by
  have hn := ha.pos.mono fun _ hi => hi.le
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  have hx' := hx.trans_tendsto ha.zero
  have he := hA.action hg hf.bounded hf'.bounded hu hv ha hx
  refine Translates.of_evaluation hr hs ha hx' ?_
  intro y hy
  let z := fun _ : ℕ => y
  let z' := (fun _ : ℕ => x ∘ (Prod.fst : ι × X → ι)) + z
  have hz : ∀ᶠ m in atTop, z m =O[l ×ˢ ⊤] (a ∘ Prod.fst) :=
    Eventually.of_forall fun _ => hy
  have hz' : ∀ᶠ m in atTop, z' m =O[l ×ˢ ⊤] (a ∘ Prod.fst) :=
    Eventually.of_forall fun _ => (hx.comp_tendsto ht).add hy
  have h₁ := he.values_at (Secant.apply_bounded hf.bounded hu)
    (Secant.apply_bounded hf'.bounded hv) ha.zero hx' ht hz
  have h₂ := hh.values_at hp hq ha.zero hx' ht hz
  have he₁ := ((factor_iff_close hn).mp hf).2
  have he₂ := ((factor_iff_close hn).mp hf').2
  have he₃ : Close l a s (Series.apply B v + q) := by
    simpa only [sub_add_cancel] using he₂.add (Close.refl q)
  have he₄ : Close l a r (Series.apply A u + p) := by
    simpa only [sub_add_cancel] using he₁.add (Close.refl p)
  have h₃ : Agree (l ×ˢ ⊤) (a ∘ Prod.fst) (values (s ∘ Prod.fst) z)
      (values (Series.apply B v ∘ Prod.fst) z + values (q ∘ Prod.fst) z) := by
    rw [← values_add]
    intro N
    filter_upwards [hz] with m hm
    exact he₃.evaluate ht (hm.trans_tendsto (ha.zero.comp ht)) m N
  have h₄ : Agree (l ×ˢ ⊤) (a ∘ Prod.fst) (values (r ∘ Prod.fst) z')
      (values (Series.apply A u ∘ Prod.fst) z' + values (p ∘ Prod.fst) z') := by
    rw [← values_add]
    intro N
    filter_upwards [hz'] with m hm
    exact he₄.evaluate ht (hm.trans_tendsto (ha.zero.comp ht)) m N
  exact h₃.trans ((h₁.add h₂).trans h₄.symm)

def column (P : E →L[ℝ] F) (p : Family ι X E) : Family ι X F :=
  fun i => centered (P.compFormalMultilinearSeries (p i))

def offset (P : E →L[ℝ] F) (p q : Family ι X E) (i : ι) : F :=
  P (Path.origin (q i) - Path.origin (p i))

theorem column_jet (P : E →L[ℝ] F) (p : Family ι X E) (m : ℕ) (x : ι → X) (i : ι) :
    jet (column P p) m x i = P (jet p m x i - Path.origin (p i)) := by
  have he := Secant.linear_jet P p m x i
  rw [jet, partialSum_split] at he
  rw [map_sub, ← he]
  exact (add_sub_cancel_left _ _).symm

theorem Translates.column_origin (h : Translates l a x p q) (P : E →L[ℝ] F) (N : ℕ) :
    ∀ᶠ m in atTop, (fun i => jet (column P p) m x i - offset P p q i)
      =O[l] fun i => a i ^ N := by
  filter_upwards [h.origin N] with m hm
  refine ((P.isBigO_comp _ _).trans hm).neg_left.congr_left fun i => ?_
  rw [column_jet, offset, ← map_sub, sub_sub_sub_cancel_right]
  exact (map_neg P _).symm.trans (by rw [neg_sub])

theorem Translates.step [CompleteSpace F] (h : Translates l a x p q) (P : E →L[ℝ] F)
    (hp : BoundedCoeff l p) (hu : BoundedCoeff l u) (ha : PositiveScale l a)
    (hx : x =O[l] a) (he : ∀ᶠ i in l, Path.origin (u i) = x i) :
    ∃ b : Family ι X F, BoundedCoeff l b ∧ Secant.Step l a (column P p) u b ∧
      ∀ i, Path.origin (b i) = offset P p q i := by
  refine Move.step (centered_bounded (bounded_linear P hp)) hu
    (hx.congr' (he.mono fun _ hi => hi.symm) EventuallyEq.rfl) ha he ?_
  intro N
  simpa only [column, Path.origin, centered_zero, _root_.zero_apply, zero_add] using!
    h.column_origin P N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
