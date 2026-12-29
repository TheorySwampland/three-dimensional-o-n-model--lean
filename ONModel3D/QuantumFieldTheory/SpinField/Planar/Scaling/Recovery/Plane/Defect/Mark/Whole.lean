module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Whole.Coordinate
import Mathlib.Tactic.Ring

/-! The complete double path equals the product of every tile body and seam. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board
open Pressure.Thermal
open Scaling.Equator.Loop.Time.Light
open Space
open scoped Classical Kronecker

private theorem time_next (S : ℕ+) (t : Fin S.val) :
    ((t+1).val : ZMod S.val) = (t.val : ZMod S.val) + 1 := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add, Fin.val_one', ZMod.natCast_mod, Nat.cast_one]

private theorem row_atom (n : ℕ) (S : ℕ+) (x : PairRow n S) :
    (Defect.Chess.double n S).atom x = Double.siteWeight (readRow n S x) := by
  let e := (Joint.residueFin S.val).symm
  simp only [Defect.Chess.double, Slab.Chess.spatial, Double.siteWeight, Double.mass,
    Double.parallel, Double.bond, readRow_apply]
  rw [← e.prod_comp, ← e.prod_comp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have he (j : Fin S.val) : e j = (j.val : ZMod S.val) := rfl
  rw [he, time_next]
  ring

private theorem row_bond (n : ℕ) (S : ℕ+) (x y : PairRow n S) :
    (Defect.Chess.double n S).bond x y = Double.across (readRow n S x) (readRow n S y) := by
  let e := (Joint.residueFin S.val).symm
  simp only [Defect.Chess.double, Slab.Chess.spatial, Slab.Kernel.vertical,
    Matrix.kroneckerMap_apply, Double.across, Double.parallel, Double.bond, readRow_apply]
  rw [← e.prod_comp, ← e.prod_comp, ← Finset.prod_mul_distrib]
  rfl

variable {N : ℕ+}

private theorem blockAxis_inner (W : ZMod N.val → ℕ+) {b : ℕ}
    (hb : (Joint.length W).val = b) (o : ZMod b) (i : ZMod N.val)
    (x : Fin (W i).val) (hx : x.val+1 < (W i).val) :
    blockAxis W hb o ⟨i,x⟩ + 1 = blockAxis W hb o ⟨i,⟨x.val+1,hx⟩⟩ := by
  rw [blockAxis_apply, blockAxis_apply]
  change o+(Joint.offset W i.val : ZMod b)+(x.val : ZMod b)+1 =
    o+(Joint.offset W i.val : ZMod b)+((x.val+1 : ℕ) : ZMod b)
  rw [Nat.cast_add, Nat.cast_one, add_assoc]

private theorem blockAxis_wall (W : ZMod N.val → ℕ+) {b : ℕ}
    (hb : (Joint.length W).val = b) (o : ZMod b) (i : ZMod N.val) :
    blockAxis W hb o ⟨i,endpoint (W i) true⟩ + 1 = blockAxis W hb o ⟨i+1,0⟩ := by
  subst b
  have hend : (endpoint (W i) true).val+1 = (W i).val :=
    le_antisymm (Nat.succ_le_of_lt (endpoint (W i) true).isLt) (Pillow.endpoint_last (W i))
  have he : ((endpoint (W i) true).val : ZMod (Joint.length W).val) + 1 =
      ((W i).val : ZMod (Joint.length W).val) := by
    rw [← Nat.cast_one, ← Nat.cast_add, hend]
  rw [blockAxis_apply, blockAxis_apply, Joint.offset_next]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, add_assoc, he]

private theorem axis_line {n m : ℕ} (W : ZMod N.val → ℕ+) {b : ℕ}
    (hb : (Joint.length W).val = b) (o : ZMod b) (v : ZMod b → Double.Column n m)
    (i : ZMod N.val) :
    (∏ x : Fin (W i).val, Double.across (v (blockAxis W hb o ⟨i,x⟩))
        (v (blockAxis W hb o ⟨i,x⟩ + 1))) =
      inside (fun x => v (blockAxis W hb o ⟨i,x⟩)) *
        Double.across (v (blockAxis W hb o ⟨i,endpoint (W i) true⟩))
          (v (blockAxis W hb o ⟨i+1,0⟩)) := by
  let u (x : Fin (W i).val) := v (blockAxis W hb o ⟨i,x⟩)
  let f (x : Fin (W i).val) := Double.across (u x) (v (blockAxis W hb o ⟨i,x⟩ + 1))
  have hf (x : Fin (W i).val) (hx : x.val+1 < (W i).val) :
      f x = Double.across (u x) (u ⟨x.val+1,hx⟩) :=
    congrArg (fun a => Double.across (u x) (v a)) (blockAxis_inner W hb o i x hx)
  have h := line_product u f (fun _ => 1) hf (fun _ _ => rfl)
  simp only [mul_one] at h
  change (∏ x, f x) = _
  rw [h]
  unfold f
  rw [blockAxis_wall]

theorem whole_path (n : ℕ) (S : ℕ+) (W H : ZMod N.val → ℕ+) {b d : ℕ}
    (hb : (Joint.length W).val = b) (hd : (Joint.length H).val = d)
    [NeZero b] [NeZero d] (o : ZMod b) (p : ZMod d)
    (f : Slab.Chess.Field (PairRow n S) b d) :
    (Defect.Chess.double n S).path f = full (whole n S W H hb hd o p f) := by
  let ex := blockAxis W hb o
  let ey := blockAxis H hd p
  let u := whole n S W H hb hd o p f
  let read (x : ZMod b) (y : ZMod d) := readRow n S (f x y)
  let weight (x : ZMod b) (y : ZMod d) :=
    Double.siteWeight (read x y) * Double.across (read x y) (read x (y+1)) *
      Double.across (read x y) (read (x+1) y)
  calc
    _ = ∏ x, ∏ y, weight x y := by
      simp only [Slab.Chess.Model.path, weight, read, row_atom, row_bond]
    _ = ∏ x : Σ i : ZMod N.val, Fin (W i).val,
          ∏ y : Σ j : ZMod N.val, Fin (H j).val, weight (ex x) (ey y) := by
      calc
        _ = ∏ x : ZMod b, ∏ y : Σ j : ZMod N.val, Fin (H j).val, weight x (ey y) :=
          Finset.prod_congr rfl fun x _ => (ey.prod_comp (weight x)).symm
        _ = _ := (ex.prod_comp (fun x => ∏ y, weight x (ey y))).symm
    _ = ∏ i : Pillow.Tile N, ∏ x : Fin (W i.1).val, ∏ y : Fin (H i.2).val,
          weight (ex ⟨i.1,x⟩) (ey ⟨i.2,y⟩) := by
      simp only [Fintype.prod_sigma, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_comm
    _ = _ := by
      change _ = full u
      rw [full]
      refine Finset.prod_congr rfl fun i _ => ?_
      let X (x : Fin (W i.1).val) (y : Fin (H i.2).val) :=
        Double.across (u i x y) (read (ex ⟨i.1,x⟩ + 1) (ey ⟨i.2,y⟩))
      let Y (x : Fin (W i.1).val) (y : Fin (H i.2).val) :=
        Double.across (u i x y) (read (ex ⟨i.1,x⟩) (ey ⟨i.2,y⟩ + 1))
      have hx (y : Fin (H i.2).val) :
          (∏ x, X x y) = inside (fun x => u i x y) *
            Double.across (vertical (u i) true y) (vertical (u (i.1+1,i.2)) false y) :=
        axis_line W hb o (fun x => read x (ey ⟨i.2,y⟩)) i.1
      have hy (x : Fin (W i.1).val) :
          (∏ y, Y x y) = inside (u i x) *
            Double.across (horizontal (u i) true x) (horizontal (u (i.1,i.2+1)) false x) :=
        axis_line H hd p (fun y => read (ex ⟨i.1,x⟩) y) i.2
      change (∏ x, ∏ y, Double.siteWeight (u i x y) * Y x y * X x y) = _
      simp only [Finset.prod_mul_distrib]
      have hswap : (∏ x, ∏ y, X x y) = ∏ y, ∏ x, X x y := Finset.prod_comm
      rw [hswap]
      simp_rw [hx, hy]
      simp only [body, join, Finset.prod_mul_distrib]
      ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
