module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Column.Arrange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Gap.Attach

/-! Read an active column against the two transverse ring kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Space
open scoped Classical

set_option synthInstance.maxSize 1024

variable (n : ℕ) (T d b c : ℕ+)

def columnWeight (p : Bool → Bool → Label n T.val d) (x : Bool → Rect n T.val d c) : ℝ :=
  ∏ s, body (x s) * ∏ r, cover (p s r) (horizontal (x s) r)

def columnSide (x : Bool → Rect n T.val d c) (z : Bool) (i : Loop n T b c) : ℝ :=
  (∏ r, retain (fun _ _ => none) (i.1 r)) *
    ∏ s, openEdge (vertical (x s) (!z)) (i.2 s)

def columnRead (p : Bool → Bool → Label n T.val d) (i : Bool → Loop n T b c) : ℝ :=
  ∑ x : Bool → Rect n T.val d c, columnWeight n T d c p x *
    ∏ z, columnSide n T d b c x z (i z)

variable (a : ℕ+)

def columnEnd (x : Bool → Rect n T.val d c) (U : Belt n T b c a) (z t : Bool) : ℝ :=
  (∏ r, idle ((loopEnd U t).1 r)) * ∏ s, join ((loopEnd U t).2 s) (vertical (x s) (!z))

private theorem pair_column (x y : Bool → Rect n T.val d c) (z : Bool) :
    pairing (circle n T b c ^ a.val) (columnSide n T d b c x z) (columnSide n T d b c y z) =
      ∑ U : Belt n T b c a, belt U.1 U.2 * columnEnd n T d b c a x U z false *
        columnEnd n T d b c a y U z true := by
  rw [pairing_kernel _ (fun U : Belt n T b c a => belt U.1 U.2)
    (fun U => loopEdge (loopEnd U false)) (fun U => loopEdge (loopEnd U true))
      (circle_pow n T b c a)]
  have h (x : Bool → Rect n T.val d c) (U : Belt n T b c a) (t : Bool) :
      (∑ i : Loop n T b c, loopEdge (loopEnd U t) i * columnSide n T d b c x z i) =
        columnEnd n T d b c a x U z t :=
    loop_attach (loopEnd U t) (fun _ _ _ => none) (fun s => vertical (x s) (!z))
  simp only [h]

theorem column_pair_sum (p q : Bool → Bool → Label n T.val d) :
    pairing (twins (circle n T b c) ^ a.val) (columnRead n T d b c p) (columnRead n T d b c q) =
      ∑ x : Bool → Rect n T.val d c, ∑ y : Bool → Rect n T.val d c,
        columnWeight n T d c p x * columnWeight n T d c q y *
          ∑ U : Bool → Belt n T b c a, ∏ z, belt (U z).1 (U z).2 *
            columnEnd n T d b c a x (U z) z false * columnEnd n T d b c a y (U z) z true := by
  unfold columnRead
  rw [pairing_sum, twins_pow]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [pairing_twins]
  simp_rw [pair_column]
  rw [Fintype.prod_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
