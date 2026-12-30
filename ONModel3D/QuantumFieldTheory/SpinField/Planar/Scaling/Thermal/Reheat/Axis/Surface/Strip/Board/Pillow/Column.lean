module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Column.Arrange
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Column

/-! The two transverse thermal columns reconstruct the complementary aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Rect Line Label endpoint vertical horizontal Oriented)
open Strip.Board.Space
  (inside body cover idle join cylinder line_product oriented_body idle_comp
   cover_comp join_comp join_comm)
open scoped Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four FourIndex)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Quad twins twins_pow pairing pairing_sum pairing_twins pairing_kernel
   sew_entry Strip Loop Belt retain loopEnd)
open Strip.Board.Space
  (openEdge quad_join quad_cover loopEdge loop_attach circle circle_pow)
open Optimize
open scoped Kronecker

set_option synthInstance.maxSize 2048

open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (transposeRect transposeRect_apply horizontal_transposeRect vertical_transposeRect)

section

variable {n m : ℕ} {w h : ℕ+} (u : Rect n m w h)

@[simp] theorem body_transposeRect [NeZero m] : body β (transposeRect n m w h u) = body β u := by
  have hsite : (∏ j, ∏ i, Strip.Board.Double.siteWeight β (u i j)) =
      ∏ i, ∏ j, Strip.Board.Double.siteWeight β (u i j) := Finset.prod_comm
  simp only [body, transposeRect_apply, hsite]
  ac_rfl

end

section

variable (n : ℕ) (T d b c : ℕ+)

def columnWeight (p : Bool → Bool → Label n T.val d) (x : Bool → Rect n T.val d c) : ℝ :=
  ∏ s, body β (x s) * ∏ r, cover β (p s r) (horizontal (x s) r)

def columnSide (x : Bool → Rect n T.val d c) (z : Bool) (i : Loop n T b c) : ℝ :=
  (∏ r, retain (fun _ _ => none) (i.1 r)) *
    ∏ s, openEdge β (vertical (x s) (!z)) (i.2 s)

def columnRead (p : Bool → Bool → Label n T.val d) (i : Bool → Loop n T b c) : ℝ :=
  ∑ x : Bool → Rect n T.val d c, columnWeight β n T d c p x *
    ∏ z, columnSide β n T d b c x z (i z)

variable (a : ℕ+)

def columnEnd (x : Bool → Rect n T.val d c) (U : Belt n T b c a) (z t : Bool) : ℝ :=
  (∏ r, idle β ((loopEnd U t).1 r)) * ∏ s, join β ((loopEnd U t).2 s) (vertical (x s) (!z))

private theorem pair_column (x y : Bool → Rect n T.val d c) (z : Bool) :
    pairing (circle β n T b c ^ a.val) (columnSide β n T d b c x z) (columnSide β n T d b c y z) =
      ∑ U : Belt n T b c a, belt β U.1 U.2 * columnEnd β n T d b c a x U z false *
        columnEnd β n T d b c a y U z true := by
  rw [pairing_kernel _ (fun U : Belt n T b c a => belt β U.1 U.2)
    (fun U => loopEdge β (loopEnd U false)) (fun U => loopEdge β (loopEnd U true))
      (circle_pow β n T b c a)]
  have h (x : Bool → Rect n T.val d c) (U : Belt n T b c a) (t : Bool) :
      (∑ i : Loop n T b c, loopEdge β (loopEnd U t) i * columnSide β n T d b c x z i) =
        columnEnd β n T d b c a x U z t :=
    loop_attach β (loopEnd U t) (fun _ _ _ => none) (fun s => vertical (x s) (!z))
  simp only [h]

theorem column_pair_sum (p q : Bool → Bool → Label n T.val d) :
    pairing (twins (circle β n T b c) ^ a.val) (columnRead β n T d b c p) (columnRead β n T d b c q) =
      ∑ x : Bool → Rect n T.val d c, ∑ y : Bool → Rect n T.val d c,
        columnWeight β n T d c p x * columnWeight β n T d c q y *
          ∑ U : Bool → Belt n T b c a, ∏ z, belt β (U z).1 (U z).2 *
            columnEnd β n T d b c a x (U z) z false * columnEnd β n T d b c a y (U z) z true := by
  unfold columnRead
  rw [pairing_sum, twins_pow]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [pairing_twins]
  simp_rw [pair_column]
  rw [Fintype.prod_sum]

end

variable (n : ℕ) (T d a b c : ℕ+)

private theorem exterior_columns (q : Marks n T.val d) (U : Outer n T.val d a b c) :
    let V := columnArrange n T d a b c U
    exterior β q U =
      (∏ t, columnWeight β n T d c (fun s r => q s r t) (V.1 t)) *
        ∏ z, belt β (V.2 z).1 (V.2 z).2 *
          ∏ t, columnEnd β n T d b c a (V.1 t) (V.2 z) z t := by
  dsimp only
  have hband : (∏ r, ∏ z, body β (U.1 r z)) = ∏ z, ∏ r, body β (U.1 r z) := Finset.prod_comm
  have hcorner : (∏ s, ∏ z, body β (U.2.2 s z)) = ∏ z, ∏ s, body β (U.2.2 s z) := Finset.prod_comm
  have hgap : (∏ s, ∏ t, body β (U.2.1 s t)) = ∏ t, ∏ s, body β (U.2.1 s t) := Finset.prod_comm
  have hcover : (∏ s, ∏ t, ∏ r, cover β (q s r t) (horizontal (U.2.1 s t) r)) =
      ∏ t, ∏ s, ∏ r, cover β (q s r t) (horizontal (U.2.1 s t) r) := Finset.prod_comm
  have hy :
      (∏ r, ∏ s, ∏ z, join β (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r)) =
        ∏ z, ∏ r, ∏ s, join β (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r) :=
    prod_rotate _
  have hx :
      (∏ s, ∏ t, ∏ z, join β (vertical (U.2.1 s t) (!z)) (vertical (U.2.2 s z) t)) =
        ∏ z, ∏ t, ∏ s, join β (vertical (U.2.2 s z) t) (vertical (U.2.1 s t) (!z)) := by
    rw [prod_rotate]
    refine Finset.prod_congr rfl fun z _ => Finset.prod_comm.trans ?_
    exact Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun s _ => join_comm β _ _
  have hidle (t : Bool) : (∏ r, ∏ z, idle β (vertical (U.1 r z) t)) =
      ∏ z, ∏ r, idle β (vertical (U.1 r z) t) := Finset.prod_comm
  have hends : (∏ r, ∏ z, idle β (vertical (U.1 r z) false)) *
      (∏ r, ∏ z, idle β (vertical (U.1 r z) true)) =
        ∏ z, ∏ t, ∏ r, idle β (vertical (U.1 r z) t) := by
    rw [hidle false, hidle true, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [Fintype.prod_bool (fun t => ∏ r, idle β (vertical (U.1 r z) t))]
    exact mul_comm _ _
  simp only [exterior, cylinder, belt, opening, columnWeight, columnEnd, loopEnd,
    columnArrange_gap, columnArrange_band, columnArrange_corner, body_transposeRect,
    horizontal_transposeRect, vertical_transposeRect, Finset.prod_mul_distrib]
  rw [hband, hcorner, hgap, hcover, hy, hx, ← hends]
  ac_rfl

theorem column_pairing (q : Marks n T.val d) :
    pairing (twins (circle β n T b c) ^ a.val)
      (columnRead β n T d b c (fun s r => q s r false))
      (columnRead β n T d b c (fun s r => q s r true)) =
        ∑ U : Outer n T.val d a b c, exterior β q U := by
  let e := columnArrange n T d a b c
  let f := Equiv.boolArrowEquivProd (Bool → Rect n T.val d c)
  rw [column_pair_sum, ← e.symm.sum_comp, Fintype.sum_prod_type,
    ← f.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  let V := (f.symm (x,y),B)
  have h := exterior_columns β n T d a b c q (e.symm V)
  have he : columnArrange n T d a b c (e.symm V) = V := e.apply_symm_apply V
  dsimp only at h
  rw [he] at h
  change _ = exterior β q (e.symm V)
  rw [h]
  have hweight :
      (∏ t, columnWeight β n T d c (fun s r => q s r t) (V.1 t)) =
        columnWeight β n T d c (fun s r => q s r false) x *
          columnWeight β n T d c (fun s r => q s r true) y := by
    rw [Fintype.prod_bool]
    exact mul_comm _ _
  have hbelt :
      (∏ z, belt β (V.2 z).1 (V.2 z).2 * ∏ t, columnEnd β n T d b c a (V.1 t) (V.2 z) z t) =
        ∏ z, belt β (B z).1 (B z).2 * columnEnd β n T d b c a x (B z) z false *
          columnEnd β n T d b c a y (B z) z true := by
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [Fintype.prod_bool]
    change belt β (B z).1 (B z).2 *
      (columnEnd β n T d b c a y (B z) z true * columnEnd β n T d b c a x (B z) z false) = _
    ac_rfl
  rw [hweight, hbelt]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile
end
