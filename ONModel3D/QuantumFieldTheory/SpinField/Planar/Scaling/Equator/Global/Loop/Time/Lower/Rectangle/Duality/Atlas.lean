module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Equiv
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Block
import Mathlib.Tactic.FinCases

/-! Flat spatial coordinates for the joined inner and exterior boards. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Atlas

open Light.Slab
open Recovery.Plane
open Defect.Cell (board split tiles)
open Pressure.Thermal.Joint (length whole wholeEquiv wholeEquiv_apply whole_step atlas_left front offset)

private theorem complement (p : Pressure.Thermal.Pillow.Tile Defect.Cell.size) :
    p ∈ tiles true ↔ p ∉ tiles false :=
  Finset.mem_compl

private theorem split_zero (d a : ℕ+) : split d a 0 = d := ite_eq_left rfl

private theorem length_split (d a : ℕ+) : length (split d a) = d+a := by
  apply Subtype.ext
  change (∑ i : ZMod Defect.Cell.size.val, (split d a i).val) = d.val+a.val
  have hu : (Finset.univ : Finset (ZMod Defect.Cell.size.val)) = {0,1} := by decide
  have h01 : (0 : ZMod Defect.Cell.size.val) ∉ ({1} : Finset (ZMod Defect.Cell.size.val)) :=
    by decide
  have h10 : (1 : ZMod Defect.Cell.size.val) ≠ 0 := by decide
  rw [hu,Finset.sum_insert h01,Finset.sum_singleton]
  rw [split_zero,show split d a 1 = a from ite_eq_right h10]

private def rebase (d a u c : ℕ+) :
    Flat.Section (length (split d a)) (length (split u c)) ≃ Flat.Section (d+a) (u+c) :=
  (ZMod.ringEquivCongr (congrArg PNat.val (length_split d a))).toEquiv.prodCongr
    (ZMod.ringEquivCongr (congrArg PNat.val (length_split u c))).toEquiv

private theorem rebase_step (d a u c : ℕ+) (j : Fin 2)
    (z : Flat.Section (length (split d a)) (length (split u c))) :
    rebase d a u c (z + ![(1,0),(0,1)] j) =
      rebase d a u c z + Angular.sectionStep (d+a) (u+c) j := by
  let X := ZMod.ringEquivCongr (congrArg PNat.val (length_split d a))
  let Y := ZMod.ringEquivCongr (congrArg PNat.val (length_split u c))
  let step : Fin 2 → Flat.Section (length (split d a)) (length (split u c)) :=
    ![(1,0),(0,1)]
  change (X (z.1 + (step j).1),Y (z.2 + (step j).2)) =
    (X z.1 + (Angular.sectionStep (d+a) (u+c) j).1,
      Y z.2 + (Angular.sectionStep (d+a) (u+c) j).2)
  fin_cases j
  · refine Prod.ext ?_ ?_
    · change X (z.1+1) = X z.1 + 1
      rw [map_add,map_one]
    · change Y (z.2+0) = Y z.2 + 0
      simp only [add_zero]
  · refine Prod.ext ?_ ?_
    · change X (z.1+0) = X z.1 + 0
      simp only [add_zero]
    · change Y (z.2+1) = Y z.2 + 1
      rw [map_add,map_one]

/-- The first coordinate is the width and the second coordinate is the height. -/
def join (d a u c : ℕ+) :
    (board d a u c false).Site ⊕ (board d a u c true).Site ≃ Flat.Section (d+a) (u+c) :=
  (Pressure.Thermal.Joint.atlas (split d a) (split u c) complement).trans
    ((wholeEquiv (split d a) (split u c)).trans (rebase d a u c))

/-- Moving one lattice step on the joined board agrees with moving on the flat torus. -/
theorem joint (d a u c : ℕ+) :
    Pressure.Thermal.Joint.Compatible (board d a u c false) (board d a u c true)
      (fun j (z : Flat.Section (d+a) (u+c)) => z + Angular.sectionStep (d+a) (u+c) j)
      (join d a u c)
      (Pressure.Thermal.Joint.pairing (split d a) (split u c)
        (A := tiles false) (B := tiles true) (fun _ => Finset.mem_compl)) := by
  let W := split d a
  let H := split u c
  let E := (wholeEquiv W H).trans (rebase d a u c)
  have hstep (j : Fin 2) (x : Pressure.Thermal.Cell (Pressure.Thermal.Joint.fullShape W H)) :
      E ((whole W H).step j x) = E x + Angular.sectionStep (d+a) (u+c) j := by
    change rebase d a u c (wholeEquiv W H ((whole W H).step j x)) = _
    rw [whole_step]
    exact rebase_step d a u c j (wholeEquiv W H x)
  have hc := Pressure.Thermal.Joint.compatible W H complement
  refine ⟨hc.side,?_,?_⟩
  · intro j x
    change E (Pressure.Thermal.Joint.atlas W H complement (.inl x)) +
      Angular.sectionStep (d+a) (u+c) j = _
    rw [← hstep,hc.left j x]
    split <;> rfl
  · intro j y
    change E (Pressure.Thermal.Joint.atlas W H complement (.inr y)) +
      Angular.sectionStep (d+a) (u+c) j = _
    rw [← hstep,hc.right j y]
    split <;> rfl

private theorem origin_tile (p : ↥(tiles false)) : p.val = (0,0) :=
  Finset.mem_singleton.mp p.property

private def fiber (d a u c : ℕ+) (p : ↥(tiles false)) :
    (Fin d.val × Fin u.val) ≃ (Fin (split d a p.val.1).val × Fin (split u c p.val.2).val) := by
  have h₁ : p.val.1 = 0 := congrArg Prod.fst (origin_tile p)
  have h₂ : p.val.2 = 0 := congrArg Prod.snd (origin_tile p)
  exact (finCongr (by rw [h₁,split_zero])).prodCongr (finCongr (by rw [h₂,split_zero]))

private def blockIndex (d a u c : ℕ+) :
    (Fin d.val × Fin u.val) ≃ Balance.Heat.Board.Pillow.Block (split d a) (split u c) (tiles false) := by
  let o : ↥(tiles false) := ⟨(0,0),Finset.mem_singleton_self _⟩
  refine ⟨fun x => ⟨o,fiber d a u c o x⟩,fun y => (fiber d a u c y.1).symm y.2,
    fun x => (fiber d a u c o).symm_apply_apply x, ?_⟩
  rintro ⟨p,x⟩
  have hp : p = o := Subtype.ext (origin_tile p)
  subst p
  exact congrArg (Sigma.mk o) ((fiber d a u c o).apply_symm_apply x)

/-- Coordinates on the distinguished inner tile, ordered by width and height. -/
def inside (d a u c : ℕ+) : Fin d.val × Fin u.val ≃ (board d a u c false).Site :=
  (blockIndex d a u c).trans (Balance.Heat.Board.Pillow.block (split d a) (split u c) (tiles false))

/-- The inner tile starts at the origin in both torus coordinates. -/
theorem left (d a u c : ℕ+) (i : Fin d.val) (j : Fin u.val) :
    join d a u c (.inl (inside d a u c (i,j))) =
      ((i.val : ZMod (d+a).val),(j.val : ZMod (u+c).val)) := by
  let x := inside d a u c (i,j)
  have ht : x.val.tile.1.val = (0,0) := rfl
  have hx : x.val.coord 0 = (i.val : ℤ) := rfl
  have hy : x.val.coord 1 = (j.val : ℤ) := rfl
  change rebase d a u c (wholeEquiv (split d a) (split u c)
    (Pressure.Thermal.Joint.atlas (split d a) (split u c) complement (.inl x))) = _
  rw [atlas_left,wholeEquiv_apply]
  simp only [front,ht,hx,hy,ZMod.val_zero,offset,Finset.range_zero,
    Finset.sum_empty,Nat.cast_zero,zero_add,Int.cast_natCast]
  let X := ZMod.ringEquivCongr (congrArg PNat.val (length_split d a))
  let Y := ZMod.ringEquivCongr (congrArg PNat.val (length_split u c))
  exact Prod.ext (map_natCast X i.val) (map_natCast Y j.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Atlas
end
