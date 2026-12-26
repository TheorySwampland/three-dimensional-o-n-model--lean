module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict.Selection

/-! The local layout discards off-component fine rows and keeps the cells on selected layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict

open Finset


variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
    {D : Finset (Tag f n)} {g' W' B' : ℕ}

variable (J : Selection A r D g' W' B')

/-- Slots outside the component have empty domain and the zero row. -/
def Selection.layout : Layout B' f where
  p := A.p
  o := A.o ∘ J.layer
  S := A.S ∘ J.layer
  w := A.w ∘ J.layer
  d := A.d ∘ J.layer
  E := A.E ∘ J.layer
  a := A.a
  T := ∅
  l := J.index ∘ A.l
  c := fun e => if Sum.inl e ∈ D then A.c e else 1
  u := A.u
  V := fun e => if Sum.inl e ∈ D then A.V e else ∅
  H := fun e => if Sum.inl e ∈ D then A.H e else 0

theorem Selection.fine {e : Fin f} (he : Sum.inl e ∈ D) :
    J.layer (J.index (A.l e)) = A.l e := J.active _ he

theorem Selection.coarse {e : Fin n} (he : Sum.inr e ∈ D) :
    J.layer (J.index (r e)) = r e := J.active _ he

theorem Selection.layers (h : A.Good g W R k K ε b) :
    Layers J.layout.p g' W' R k ε b J.layout.o J.layout.S J.layout.w J.layout.d J.layout.E :=
  ⟨J.depth,fun _ _ hl => h.layers.apart _ _ (J.layer.injective.ne hl),
    fun l => h.layers.range (J.layer l), fun l => h.layers.full (J.layer l),
    fun l => h.layers.side_le (J.layer l), fun l => h.layers.side_small (J.layer l),
    fun l => h.layers.side_ge (J.layer l), fun l => h.layers.low (J.layer l)⟩

theorem zero_high (hb : 1 ≤ b) (o : Site) (k : ℕ) : High o 1 k b 0 := by
  refine ⟨⟨le_rfl,fun _ _ h => (h rfl).elim,0,.inl rfl,fun x y => ?_⟩,?_⟩
  · simpa using zero_le_one.trans hb
  · intros
    simp

theorem Selection.good (h : A.Good g W R k K ε b)
    (ho : ∀ a ∈ D, a ∉ A.except n) : J.layout.Good g' W' R k K ε b := by
  refine ⟨J.layers h,h.shift,fun e _ => ?_,fun e he => (notMem_empty e he).elim⟩
  simp only [layout,Function.comp_apply]
  by_cases he : Sum.inl e ∈ D
  · simp only [ite_eq_left he,J.fine he]
    exact h.ordinary e (fun ht => ho _ he (mem_map.mpr ⟨e,ht,rfl⟩))
  · simp only [ite_eq_right he]
    exact ⟨zero_high h.shift.one_le _ _,(h.layers.projection h.shift.one_le _).side,
      empty_subset _,fun x hx => (notMem_empty x hx).elim⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict
end
