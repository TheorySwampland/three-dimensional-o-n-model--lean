module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Rounding

/-! Reindex the actual singletons and the entire chains of a tone. A template
point is rotated about its marked center with its own label and color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Network Network.Diagram
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open Magnetic.Word.Geometry (scene)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {s s' : Shape} {x : Data s} {y : Data s'} {a : Group3}

structure Motion (a : Group3) {s s' : Shape} (x : Data s) (y : Data s') where
  leg : Leg s ≃ Leg s'
  ring : Chain s ≃ Chain s'
  length : ∀ i, s'.2.2 (ring i) = s.2.2 i
  pin : ∀ i, y.1 (leg i) =
    (point_linear a.1 (x.1 i).1,(x.1 i).2.1,a.2.perm (x.1 i).2.2)
  seat : ∀ i, y.2 (ring i) = (point_linear a.1 (x.2 i).1,(x.2 i).2)

def drawn (a : Group3) (w : Flow.Family) (q : Fin w.1 → ℕ) (h : q = Flow.kinds w) :
    Motion a (Tree.drawing w) (Flow.draw q (Cube.family a w).2) := by
  subst q
  refine ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,?_,?_⟩
  · intro i
    let j := Flow.pick (Flow.single (Flow.kinds w)) i
    change (Cube.item a (w.2 j)).pin =
      (point_linear a.1 (w.2 j).pin.1,(w.2 j).pin.2.1,a.2.perm (w.2 j).pin.2.2)
    have hm : (w.2 j).marks = 0 := Flow.pick_single (Flow.kinds w) i
    cases he : w.2 j with
    | inl z => rfl
    | inr z => rw [he] at hm; exact (Nat.succ_ne_zero z.2.2 hm).elim
  intro i
  let j := Flow.pick (Flow.chained (Flow.kinds w)) i
  change (Cube.item a (w.2 j)).seat = (point_linear a.1 (w.2 j).seat.1,(w.2 j).seat.2)
  cases w.2 j <;> rfl

def motion {κ : Type} {F : Flow.Frame κ} (a : Group3) (t : F.Tone) :
    Motion a (scene t) (scene (tone a t)) :=
  drawn a t.val.val _ (kinds a t.val.val)

namespace Motion

variable (p : Motion a x y)

def atom : Cut.Atom s ≃ Cut.Atom s' :=
  Equiv.sumCongr p.leg (Equiv.prodCongr p.ring (Equiv.prodCongr (Equiv.refl ℕ)
    (Equiv.prodCongr (point_linear a.1).toEquiv a.2.perm)))

theorem atom_leg (i : Leg s) : p.atom (.inl i) = .inl (p.leg i) := rfl

theorem atom_ring (i : Chain s) (j : ℕ) (z : Point 2) (k : Fin 2) :
    p.atom (.inr (i,j,z,k)) = .inr (p.ring i,j,point_linear a.1 z,a.2.perm k) := rfl

theorem allowed (u : Cut.Atom s) : Geometry.Allowed (p.atom u) ↔ Geometry.Allowed u := by
  rcases u with i | ⟨i,j,z,k⟩
  · rfl
  rw [p.atom_ring,Geometry.Allowed,Geometry.Allowed,p.length,Cube.radius_spin]

theorem unit (B : ℝ) (u : Cut.Atom s) : Geometry.unit B y (p.atom u) = Geometry.unit B x u := by
  rcases u with i | ⟨i,j,z,k⟩
  · rw [p.atom_leg,Geometry.unit,Geometry.unit,p.pin]
  rw [p.atom_ring,Geometry.unit,Geometry.unit,Geometry.scale,Geometry.scale,p.seat]

theorem loc (B : ℝ) (u : Cut.Atom s) :
    Geometry.loc B y (p.atom u) = point_linear a.1 (Geometry.loc B x u) := by
  rcases u with i | ⟨i,j,z,k⟩
  · rw [p.atom_leg,Geometry.loc,Geometry.loc,p.pin]
  rw [p.atom_ring,Geometry.loc,Geometry.loc,Geometry.scale,Geometry.scale,p.seat,map_add,map_smul]

theorem color (u : Cut.Atom s) : Geometry.color y (p.atom u) = a.2.perm (Geometry.color x u) := by
  rcases u with i | ⟨i,j,z,k⟩
  · rw [p.atom_leg,Geometry.color,Geometry.color,p.pin]
  rfl

theorem reference (τ : Critical.Spacing) (B : ℝ) (hb : 0 < B) (u : Cut.Atom s) :
    (Cut.label τ B hb y (p.atom u)).2.1 = (Cut.label τ B hb x u).2.1 := by
  rcases u with i | ⟨i,j,z,k⟩
  · rw [p.atom_leg,Cut.label_leg,Cut.label_leg,p.pin]
  apply Subtype.ext
  change Geometry.scale B y (p.ring i) j * τ.val = Geometry.scale B x i j * τ.val
  rw [Geometry.scale,Geometry.scale,p.seat]

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
