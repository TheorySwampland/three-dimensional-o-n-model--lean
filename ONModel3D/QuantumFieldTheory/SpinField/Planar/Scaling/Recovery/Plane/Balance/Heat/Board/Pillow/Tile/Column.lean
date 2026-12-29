module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Column.Read

/-! Pairing the two active columns reconstructs the full complementary pillow. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Space
open scoped Classical

set_option synthInstance.maxSize 1024

private theorem prod_rotate (f : Bool → Bool → Bool → ℝ) :
    (∏ r, ∏ s, ∏ z, f r s z) = ∏ z, ∏ r, ∏ s, f r s z := by
  calc
    _ = ∏ r, ∏ z, ∏ s, f r s z := Finset.prod_congr rfl fun _ _ => Finset.prod_comm
    _ = _ := Finset.prod_comm

variable (n : ℕ) (T d a b c : ℕ+)

private theorem exterior_columns (q : Marks n T.val d) (U : Outer n T.val d a b c) :
    let V := columnArrange n T d a b c U
    exterior q U =
      (∏ t, columnWeight n T d c (fun s r => q s r t) (V.1 t)) *
        ∏ z, belt (V.2 z).1 (V.2 z).2 *
          ∏ t, columnEnd n T d b c a (V.1 t) (V.2 z) z t := by
  dsimp only
  have hband : (∏ r, ∏ z, body (U.1 r z)) = ∏ z, ∏ r, body (U.1 r z) := Finset.prod_comm
  have hcorner : (∏ s, ∏ z, body (U.2.2 s z)) = ∏ z, ∏ s, body (U.2.2 s z) := Finset.prod_comm
  have hgap : (∏ s, ∏ t, body (U.2.1 s t)) = ∏ t, ∏ s, body (U.2.1 s t) := Finset.prod_comm
  have hcover : (∏ s, ∏ t, ∏ r, cover (q s r t) (horizontal (U.2.1 s t) r)) =
      ∏ t, ∏ s, ∏ r, cover (q s r t) (horizontal (U.2.1 s t) r) := Finset.prod_comm
  have hy :
      (∏ r, ∏ s, ∏ z, join (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r)) =
        ∏ z, ∏ r, ∏ s, join (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r) :=
    prod_rotate _
  have hx :
      (∏ s, ∏ t, ∏ z, join (vertical (U.2.1 s t) (!z)) (vertical (U.2.2 s z) t)) =
        ∏ z, ∏ t, ∏ s, join (vertical (U.2.2 s z) t) (vertical (U.2.1 s t) (!z)) := by
    rw [prod_rotate]
    refine Finset.prod_congr rfl fun z _ => Finset.prod_comm.trans ?_
    exact Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun s _ => join_comm _ _
  have hidle (t : Bool) : (∏ r, ∏ z, idle (vertical (U.1 r z) t)) =
      ∏ z, ∏ r, idle (vertical (U.1 r z) t) := Finset.prod_comm
  have hends : (∏ r, ∏ z, idle (vertical (U.1 r z) false)) *
      (∏ r, ∏ z, idle (vertical (U.1 r z) true)) =
        ∏ z, ∏ t, ∏ r, idle (vertical (U.1 r z) t) := by
    rw [hidle false, hidle true, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [Fintype.prod_bool (fun t => ∏ r, idle (vertical (U.1 r z) t))]
    exact mul_comm _ _
  simp only [exterior, cylinder, belt, opening, columnWeight, columnEnd, loopEnd,
    columnArrange_gap, columnArrange_band, columnArrange_corner, body_transposeRect,
    horizontal_transposeRect, vertical_transposeRect, Finset.prod_mul_distrib]
  rw [hband, hcorner, hgap, hcover, hy, hx, ← hends]
  ac_rfl

theorem column_pairing (q : Marks n T.val d) :
    pairing (twins (circle n T b c) ^ a.val)
      (columnRead n T d b c (fun s r => q s r false))
      (columnRead n T d b c (fun s r => q s r true)) =
        ∑ U : Outer n T.val d a b c, exterior q U := by
  let e := columnArrange n T d a b c
  let f := Equiv.boolArrowEquivProd (Bool → Rect n T.val d c)
  rw [column_pair_sum, ← e.symm.sum_comp, Fintype.sum_prod_type,
    ← f.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  let V := (f.symm (x,y),B)
  have h := exterior_columns n T d a b c q (e.symm V)
  have he : columnArrange n T d a b c (e.symm V) = V := e.apply_symm_apply V
  dsimp only at h
  rw [he] at h
  change _ = exterior q (e.symm V)
  rw [h]
  have hweight :
      (∏ t, columnWeight n T d c (fun s r => q s r t) (V.1 t)) =
        columnWeight n T d c (fun s r => q s r false) x *
          columnWeight n T d c (fun s r => q s r true) y := by
    rw [Fintype.prod_bool]
    exact mul_comm _ _
  have hbelt :
      (∏ z, belt (V.2 z).1 (V.2 z).2 * ∏ t, columnEnd n T d b c a (V.1 t) (V.2 z) z t) =
        ∏ z, belt (B z).1 (B z).2 * columnEnd n T d b c a x (B z) z false *
          columnEnd n T d b c a y (B z) z true := by
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [Fintype.prod_bool]
    change belt (B z).1 (B z).2 *
      (columnEnd n T d b c a y (B z) z true * columnEnd n T d b c a x (B z) z false) = _
    ac_rfl
  rw [hweight, hbelt]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
