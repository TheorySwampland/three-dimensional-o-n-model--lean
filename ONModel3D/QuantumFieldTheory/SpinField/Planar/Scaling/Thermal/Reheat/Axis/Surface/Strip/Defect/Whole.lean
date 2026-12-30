module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Chess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Whole.Coordinate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Whole
import Mathlib.Tactic.Ring

/-! Every column and spatial edge belongs to exactly one tile body or seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark

open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Space (Rect Line Label vertical horizontal endpoint)
open Strip.Board.Space (inside body cover idle join line_product)
open Planar.Recovery.Plane.Pressure.Thermal
open Planar.Recovery.Plane.Pressure.Thermal.Pillow renaming Tile → PTile
open scoped Classical

variable (β : Length.Band)
open Planar.Recovery.Plane.Defect.Mark
  (PairRow readRow readRow_apply All whole blockAxis whole_apply)
open Planar.Recovery.Plane.Defect.Mark (time_next blockAxis_inner blockAxis_wall)
open Strip.Board.Double (siteWeight across)
open scoped Kronecker

variable {N : ℕ+}

def full {n : ℕ} {S : ℕ+} {W H : ZMod N.val → ℕ+} (u : All W H n S) : ℝ :=
  ∏ i, body β (u i) *
    join β (vertical (u i) true) (vertical (u (i.1+1,i.2)) false) *
    join β (horizontal (u i) true) (horizontal (u (i.1,i.2+1)) false)

private theorem row_atom (n : ℕ) (S : ℕ+) (x : PairRow n S) :
    (Defect.Chess.double β n S).atom x = siteWeight β (readRow n S x) := by
  let e := (Joint.residueFin S.val).symm
  simp only [Defect.Chess.double, Strip.Chess.spatial, siteWeight, Double.mass,
    Strip.Board.Double.parallel, Strip.Board.Double.bond, readRow_apply]
  rw [← e.prod_comp, ← e.prod_comp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have he (j : Fin S.val) : e j = (j.val : ZMod S.val) := rfl
  rw [he, time_next]
  ring

private theorem row_bond (n : ℕ) (S : ℕ+) (x y : PairRow n S) :
    (Defect.Chess.double β n S).bond x y = across β (readRow n S x) (readRow n S y) := by
  let e := (Joint.residueFin S.val).symm
  simp only [Defect.Chess.double, Strip.Chess.spatial, Slab.Kernel.vertical,
    Matrix.kroneckerMap_apply, across, Strip.Board.Double.parallel, Strip.Board.Double.bond, readRow_apply]
  rw [← e.prod_comp, ← e.prod_comp, ← Finset.prod_mul_distrib]
  rfl

private theorem axis_line {n m : ℕ} (W : ZMod N.val → ℕ+) {b : ℕ}
    (hb : (Joint.length W).val = b) (o : ZMod b) (v : ZMod b → Double.Column n m)
    (i : ZMod N.val) :
    (∏ x : Fin (W i).val, across β (v (blockAxis W hb o ⟨i,x⟩))
        (v (blockAxis W hb o ⟨i,x⟩ + 1))) =
      inside β (fun x => v (blockAxis W hb o ⟨i,x⟩)) *
        across β (v (blockAxis W hb o ⟨i,endpoint (W i) true⟩))
          (v (blockAxis W hb o ⟨i+1,0⟩)) := by
  let u (x : Fin (W i).val) := v (blockAxis W hb o ⟨i,x⟩)
  let f (x : Fin (W i).val) := across β (u x) (v (blockAxis W hb o ⟨i,x⟩ + 1))
  have hf (x : Fin (W i).val) (hx : x.val+1 < (W i).val) :
      f x = across β (u x) (u ⟨x.val+1,hx⟩) :=
    congrArg (fun a => across β (u x) (v a)) (blockAxis_inner W hb o i x hx)
  have h := line_product β u f (fun _ => 1) hf (fun _ _ => rfl)
  simp only [mul_one] at h
  change (∏ x, f x) = _
  rw [h]
  unfold f
  rw [blockAxis_wall]

theorem whole_path (n : ℕ) (S : ℕ+) (W H : ZMod N.val → ℕ+) {b d : ℕ}
    (hb : (Joint.length W).val = b) (hd : (Joint.length H).val = d)
    [NeZero b] [NeZero d] (o : ZMod b) (p : ZMod d)
    (f : Slab.Chess.Field (PairRow n S) b d) :
    (Defect.Chess.double β n S).path f = full β (whole n S W H hb hd o p f) := by
  let ex := blockAxis W hb o
  let ey := blockAxis H hd p
  let u := whole n S W H hb hd o p f
  let read (x : ZMod b) (y : ZMod d) := readRow n S (f x y)
  let weight (x : ZMod b) (y : ZMod d) :=
    siteWeight β (read x y) * across β (read x y) (read x (y+1)) *
      across β (read x y) (read (x+1) y)
  calc
    _ = ∏ x, ∏ y, weight x y := by
      simp only [Slab.Chess.Model.path, weight, read, row_atom, row_bond]
    _ = ∏ x : Σ i : ZMod N.val, Fin (W i).val,
          ∏ y : Σ j : ZMod N.val, Fin (H j).val, weight (ex x) (ey y) := by
      calc
        _ = ∏ x : ZMod b, ∏ y : Σ j : ZMod N.val, Fin (H j).val, weight x (ey y) :=
          Finset.prod_congr rfl fun x _ => (ey.prod_comp (weight x)).symm
        _ = _ := (ex.prod_comp (fun x => ∏ y, weight x (ey y))).symm
    _ = ∏ i : PTile N, ∏ x : Fin (W i.1).val, ∏ y : Fin (H i.2).val,
          weight (ex ⟨i.1,x⟩) (ey ⟨i.2,y⟩) := by
      simp only [Fintype.prod_sigma, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_comm
    _ = _ := by
      change _ = full β u
      rw [full]
      refine Finset.prod_congr rfl fun i _ => ?_
      let X (x : Fin (W i.1).val) (y : Fin (H i.2).val) :=
        across β (u i x y) (read (ex ⟨i.1,x⟩ + 1) (ey ⟨i.2,y⟩))
      let Y (x : Fin (W i.1).val) (y : Fin (H i.2).val) :=
        across β (u i x y) (read (ex ⟨i.1,x⟩) (ey ⟨i.2,y⟩ + 1))
      have hx (y : Fin (H i.2).val) :
          (∏ x, X x y) = inside β (fun x => u i x y) *
            across β (vertical (u i) true y) (vertical (u (i.1+1,i.2)) false y) :=
        axis_line β W hb o (fun x => read x (ey ⟨i.2,y⟩)) i.1
      have hy (x : Fin (W i.1).val) :
          (∏ y, Y x y) = inside β (u i x) *
            across β (horizontal (u i) true x) (horizontal (u (i.1,i.2+1)) false x) :=
        axis_line β H hd p (fun y => read (ex ⟨i.1,x⟩) y) i.2
      change (∏ x, ∏ y, siteWeight β (u i x y) * Y x y * X x y) = _
      simp only [Finset.prod_mul_distrib]
      have hswap : (∏ x, ∏ y, X x y) = ∏ y, ∏ x, X x y := Finset.prod_comm
      rw [hswap]
      simp_rw [hx, hy]
      simp only [body, join, Finset.prod_mul_distrib]
      ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark
end
