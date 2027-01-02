module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Old

/-! Keep the actual occurrence numbering through the split into old legs, registered terminal labels and remaining point observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Assembly

open Critical Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (Index)
open Real (exp)
open scoped Classical

variable {α ι : Type} {v w : List Signal.Mark}
    {e : Index w ⊕ ι ⊕ α ≃ Index v}

def old (e : Index w ⊕ ι ⊕ α ≃ Index v) : Index w ↪ Index v :=
  ⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩

def more (e : Index w ⊕ ι ⊕ α ≃ Index v) : ι ⊕ α ↪ Index v :=
  ⟨fun i => e (.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩

def front (e : Index w ⊕ ι ⊕ α ≃ Index v) : ι ↪ Index v :=
  ⟨fun i => e (.inr (.inl i)), fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h))⟩

def rest (e : Index w ⊕ ι ⊕ α ≃ Index v) : α ↪ Index v :=
  ⟨fun i => e (.inr (.inr i)), fun _ _ h => Sum.inr.inj (Sum.inr.inj (e.injective h))⟩

theorem old_ne (e : Index w ⊕ ι ⊕ α ≃ Index v) (i : Index w) (a : ι ⊕ α) :
    old e i ≠ more e a := by
  intro h
  cases e.injective h

theorem front_ne (e : Index w ⊕ ι ⊕ α ≃ Index v) (i : ι) (a : α) :
    front e i ≠ rest e a := by
  intro h
  cases Sum.inr.inj (e.injective h)

variable [Fintype ι] [Fintype α]

theorem count (e : Index w ⊕ ι ⊕ α ≃ Index v) :
    v.length = w.length + (Fintype.card ι + Fintype.card α) := by
  simpa only [Index,Fintype.card_fin,Fintype.card_sum] using Fintype.card_congr e.symm

theorem difference (e : Index w ⊕ ι ⊕ α ≃ Index v) :
    univ \ univ.map (old e) = univ.map (more e) := by
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  rcases j with j | j
  · constructor
    · intro h
      exact ((mem_sdiff.mp h).2 (mem_map.mpr ⟨j,mem_univ _,rfl⟩)).elim
    · intro h
      obtain ⟨k,_,he⟩ := mem_map.mp h
      exact (old_ne e j k he.symm).elim
  · constructor
    · intro _
      exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
    · intro _
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro h
      obtain ⟨k,_,he⟩ := mem_map.mp h
      exact old_ne e k j he

theorem split {D : Type} [CommMonoid D] (e : Index w ⊕ ι ⊕ α ≃ Index v)
    (f : Index v → D) :
    (∏ i ∈ univ \ univ.map (old e), f i) =
      (∏ i, f (front e i)) * ∏ a, f (rest e a) := by
  rw [difference,prod_map,Fintype.prod_sum_type]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Assembly
end
