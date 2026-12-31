module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Number
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Local

/-! Only source legs carry a color. A change of colors fixes the geometry and every earlier chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit

open Recovery.Letter.Restart.Symmetry (Signed)
open Slot (Local ValidLocal)
open scoped Classical

variable (g : Signed (Fin 2)) {κ : Type} {F : Frame κ} {u : ℝ}

def recolor (z : Leg) : Leg := (z.1,z.2.1,g.perm z.2.2)

def changeItem : Item → Item := Sum.map (recolor g) id

theorem injective : Function.Injective (changeItem g) := by
  have hh : Function.LeftInverse (changeItem g⁻¹) (changeItem g) := by
    rintro (⟨z,r,i⟩|a)
    · change Sum.inl (z,r,g.perm.symm (g.perm i)) = (Sum.inl (z,r,i) : Item)
      rw [Equiv.symm_apply_apply]
    rfl
  exact hh.injective

theorem within (A B : ℝ) (x y : Item) :
    Within A B (changeItem g x) (changeItem g y) ↔ Within A B x y := by
  cases x <;> cases y <;> rfl

theorem free (A B : ℝ) (x y : Item) :
    Free A B (changeItem g x) (changeItem g y) ↔ Free A B x y := by
  cases x <;> cases y <;> rfl

def permute (w : Family) : Family := ⟨w.1, changeItem g ∘ w.2⟩

theorem nodes (w : Family) :
    Tree.nodes (permute g w) = (Tree.nodes w).image (changeItem g) := by
  rw [Tree.nodes,Tree.nodes,Finset.image_image]
  rfl

theorem valid {w : Family} (hw : ValidLocal F u w) : ValidLocal F u (permute g w) := by
  refine ⟨fun i j hij => (free g _ _ _ _).mpr (hw.1 hij),fun i => ?_,fun i => ?_⟩
  · have he (x : Item) : (changeItem g x).first = x.first := by cases x <;> rfl
    change F.period ^ F.octave (changeItem g (w.2 i)).first = (changeItem g (w.2 i)).first
    rw [he]
    exact hw.2.1 i
  have hc (x : Item) : (changeItem g x).center = x.center := by cases x <;> rfl
  have hl (x : Item) : (changeItem g x).last F.ratio.val = x.last F.ratio.val := by cases x <;> rfl
  change ‖(changeItem g (w.2 i)).center‖ + F.protect * (changeItem g (w.2 i)).last F.ratio.val < u
  rw [hc,hl]
  exact hw.2.2 i

def turn (w : Local F u) : Local F u := ⟨permute g w.val,valid g w.property⟩

def polarity (w : Family) : ℝ :=
  ∏ i, if (w.2 i).marks = 0 then g.sign (w.2 i).pin.2.2 else 1

theorem polarity_draw (w : Family) :
    (∏ i, g.sign ((Tree.data w).1 i).2.2) = polarity g w := by
  let s := single (kinds w)
  have hm : Finset.univ.image (pick s) = s := s.image_orderEmbOfFin_univ rfl
  change (∏ i : Fin s.card, g.sign (w.2 (pick s i)).pin.2.2) = _
  calc
    _ = ∏ j ∈ s, g.sign (w.2 j).pin.2.2 := by
      rw [← Finset.prod_image (f := fun j => g.sign (w.2 j).pin.2.2) (pick s).injective.injOn,hm]
    _ = _ := Finset.prod_filter _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit
end
