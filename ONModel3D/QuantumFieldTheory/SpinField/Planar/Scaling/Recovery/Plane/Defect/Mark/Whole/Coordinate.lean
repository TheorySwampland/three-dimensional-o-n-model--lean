module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Chess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Equiv
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Wall

/-! The translated torus in coordinates of all its rectangular blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board
open Pressure.Thermal
open Scaling.Equator.Loop.Time.Light

abbrev PairRow (n : ℕ) (S : ℕ+) := Slab.Chess.SpinRow n S × Slab.Chess.SpinRow n S

/-- Read the pair of cyclic time rows as a single column. -/
def readRow (n : ℕ) (S : ℕ+) : PairRow n S ≃ Double.Column n S.val :=
  (Equiv.arrowProdEquivProdArrow (ZMod S.val)
    (fun _ => Slab.Angular.Bits n) (fun _ => Slab.Angular.Bits n)).symm.trans
    ((Joint.residueFin S.val).arrowCongr (Equiv.refl _))

@[simp] theorem readRow_apply (n : ℕ) (S : ℕ+) (x : PairRow n S) (t : Fin S.val) :
    readRow n S x t = (x.1 (t.val : ZMod S.val), x.2 (t.val : ZMod S.val)) := rfl

variable {N : ℕ+}

abbrev All (W H : ZMod N.val → ℕ+) (n : ℕ) (S : ℕ+) :=
  (i : Pillow.Tile N) → Space.Rect n S.val (W i.1) (H i.2)

/-- Concatenate one axis of blocks and translate its starting point. -/
def blockAxis (W : ZMod N.val → ℕ+) {b : ℕ} (hb : (Joint.length W).val = b)
    (o : ZMod b) : (Σ i : ZMod N.val, Fin (W i).val) ≃ ZMod b :=
  (Equiv.sigmaCongrRight (fun i => (Joint.residueFin (W i).val).symm)).trans
    ((Joint.axisEquiv W).trans ((Equiv.cast (congrArg ZMod hb)).trans (Equiv.addLeft o)))

theorem blockAxis_apply (W : ZMod N.val → ℕ+) {b : ℕ} (hb : (Joint.length W).val = b)
    (o : ZMod b) (i : ZMod N.val) (x : Fin (W i).val) :
    blockAxis W hb o ⟨i,x⟩ = o + (Joint.offset W i.val : ZMod b) + (x.val : ZMod b) := by
  subst b
  change o + Joint.axisEquiv W ⟨i,(x.val : ZMod (W i).val)⟩ = _
  rw [Joint.axis_apply, ZMod.val_natCast_of_lt x.isLt, Nat.cast_add, add_assoc]

/-- Reindex the complete pair of periodic fields by tiles and local coordinates. -/
def whole (n : ℕ) (S : ℕ+) (W H : ZMod N.val → ℕ+) {b d : ℕ}
    (hb : (Joint.length W).val = b) (hd : (Joint.length H).val = d)
    (o : ZMod b) (p : ZMod d) : Slab.Chess.Field (PairRow n S) b d ≃ All W H n S := by
  let ex := blockAxis W hb o
  let ey := blockAxis H hd p
  exact
    { toFun := fun f i x y => readRow n S (f (ex ⟨i.1,x⟩) (ey ⟨i.2,y⟩))
      invFun := fun u a c =>
        let x := ex.symm a
        let y := ey.symm c
        (readRow n S).symm (u (x.1,y.1) x.2 y.2)
      left_inv := by
        intro f
        funext a c
        simp only [Equiv.symm_apply_apply]
        change f (ex (ex.symm a)) (ey (ey.symm c)) = f a c
        rw [ex.apply_symm_apply, ey.apply_symm_apply]
      right_inv := by
        intro u
        funext i x y
        simp only [Equiv.apply_symm_apply]
        let read (a : Σ k : ZMod N.val, Fin (W k).val) (c : Σ k : ZMod N.val, Fin (H k).val) :=
          u (a.1,c.1) a.2 c.2
        change read (ex.symm (ex ⟨i.1,x⟩)) (ey.symm (ey ⟨i.2,y⟩)) = read ⟨i.1,x⟩ ⟨i.2,y⟩
        rw [ex.symm_apply_apply, ey.symm_apply_apply] }

theorem whole_apply (n : ℕ) (S : ℕ+) (W H : ZMod N.val → ℕ+) {b d : ℕ}
    (hb : (Joint.length W).val = b) (hd : (Joint.length H).val = d)
    (o : ZMod b) (p : ZMod d) (f : Slab.Chess.Field (PairRow n S) b d)
    (i : Pillow.Tile N) (x : Fin (W i.1).val) (y : Fin (H i.2).val) :
    whole n S W H hb hd o p f i x y = readRow n S
      (f (o+(Joint.offset W i.1.val : ZMod b)+(x.val : ZMod b))
        (p+(Joint.offset H i.2.val : ZMod d)+(y.val : ZMod d))) := by
  change readRow n S (f (blockAxis W hb o ⟨i.1,x⟩) (blockAxis H hd p ⟨i.2,y⟩)) = _
  rw [blockAxis_apply, blockAxis_apply]

/-- The body of each tile with its two positive seams. -/
def full {n : ℕ} {S : ℕ+} {W H : ZMod N.val → ℕ+} (u : All W H n S) : ℝ :=
  ∏ i, Space.body (u i) *
    Space.join (Space.vertical (u i) true) (Space.vertical (u (i.1+1,i.2)) false) *
    Space.join (Space.horizontal (u i) true) (Space.horizontal (u (i.1,i.2+1)) false)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
