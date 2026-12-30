module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Profile
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Gap
import Mathlib.Tactic.Ring

/-! Closing the thermal gap readings against two cyclic transfers restores the exterior. -/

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

private def gapWeight {n : ℕ} {T a b : ℕ+} (x : Bool → Rect n T.val a b) : ℝ :=
  ∏ z, cylinder β (x z)

private def gapFace {n : ℕ} {T d a b : ℕ+} (p : Bool → Bool → Label n T.val d)
    (x : Bool → Rect n T.val a b) (i : Bool → Loop n T d a) : ℝ :=
  ∏ s, (∏ t, retain (p s t) ((i s).1 t)) * (∏ z, openEdge β (horizontal (x z) (!s)) ((i s).2 z))

def gapRead (n : ℕ) (T d a b : ℕ+) (p : Bool → Bool → Label n T.val d)
    (i : Bool → Loop n T d a) : ℝ :=
  ∑ x : Bool → Rect n T.val a b, (∏ z, cylinder β (x z)) *
    ∏ s, (∏ t, retain (p s t) ((i s).1 t)) *
      (∏ z, openEdge β (horizontal (x z) (!s)) ((i s).2 z))

private def beltWeight {n : ℕ} {T d a c : ℕ+} (V : Bool → Belt n T d a c) : ℝ :=
  ∏ s, belt β (V s).1 (V s).2

private def beltLeg {n : ℕ} {T d a c : ℕ+} (r : Bool) (V : Bool → Belt n T d a c)
    (i : Bool → Loop n T d a) : ℝ :=
  ∏ s, loopEdge β (loopEnd (V s) r) (i s)

private def beltClose {n : ℕ} {T d a b c : ℕ+} (p : Bool → Bool → Label n T.val d)
    (x : Bool → Rect n T.val a b) (r : Bool) (V : Bool → Belt n T d a c) : ℝ :=
  ∏ s, (∏ t, cover β (p s t) ((loopEnd (V s) r).1 t)) *
    (∏ z, Strip.Board.Space.join β ((loopEnd (V s) r).2 z) (horizontal (x z) (!s)))

set_option maxHeartbeats 1000000 in
private theorem twins_circle_entry (n : ℕ) (T d a c : ℕ+) (i j : Bool → Loop n T d a) :
    twins (circle β n T d a ^ c.val) i j =
      ∑ V : Bool → Belt n T d a c, beltWeight β V * beltLeg β false V i * beltLeg β true V j := by
  change (∏ s, (circle β n T d a ^ c.val) (i s) (j s)) = _
  simp only [circle_pow, beltWeight, beltLeg, ← Finset.prod_mul_distrib, Fintype.prod_sum]

set_option maxHeartbeats 1000000 in
private theorem close_belt {n : ℕ} {T d a b c : ℕ+} (I : Fintype (Bool → Loop n T d a))
    (p : Bool → Bool → Label n T.val d) (x : Bool → Rect n T.val a b) (r : Bool)
    (V : Bool → Belt n T d a c) :
    (@Finset.univ (Bool → Loop n T d a) I).sum (fun i => beltLeg β r V i * gapFace β p x i) =
      beltClose β p x r V := by
  let f (s : Bool) (i : Loop n T d a) := loopEdge β (loopEnd (V s) r) i *
    ((∏ t, retain (p s t) (i.1 t)) * (∏ z, openEdge β (horizontal (x z) (!s)) (i.2 z)))
  calc
    _ = (@Finset.univ (Bool → Loop n T d a) I).sum (fun i => ∏ s, f s (i s)) :=
      Finset.sum_congr rfl fun i _ => Finset.prod_mul_distrib.symm
    _ = ∏ s, ∑ i : Loop n T d a, f s i := by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr (by ext; simp only [Finset.mem_univ]) fun _ _ => rfl
    _ = _ := by simp only [f, loop_attach, beltClose]

set_option maxHeartbeats 1000000 in
private theorem exterior_weight (n : ℕ) (T d a b c : ℕ+) (q : Marks n T.val d)
    (x y : Bool → Rect n T.val a b) (V : Bool → Belt n T d a c) :
    gapWeight β (T := T) x * gapWeight β (T := T) y *
        ((beltWeight β V * beltClose β (fun s t => q s false t) x false V) *
          beltClose β (fun s t => q s true t) y true V) =
      exterior β q (outerBelt n T d a b c (x, y, V)) := by
  have hclose (p : Bool → Bool → Label n T.val d) (g : Bool → Rect n T.val a b) (r : Bool) :
      beltClose β p g r V =
        (∏ s, ∏ t, cover β (p s t) (horizontal ((V s).1 t) r)) *
        (∏ s, ∏ z, Strip.Board.Space.join β (horizontal (g z) (!s)) (horizontal ((V s).2 z) r)) := by
    rw [beltClose, Finset.prod_mul_distrib]
    apply congrArg (fun B => (∏ s, ∏ t, cover β (p s t) (horizontal ((V s).1 t) r)) * B)
    exact Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun z _ => Strip.Board.Space.join_comm β _ _
  rw [hclose, hclose]
  simp only [gapWeight, beltWeight, outerBelt, exterior, opening,
    Fintype.prod_bool, Bool.not_false, Bool.not_true]
  ac_rfl

set_option maxHeartbeats 2000000 in
theorem gap_pairing (n : ℕ) (T d a b c : ℕ+) (q : Marks n T.val d) :
    pairing (twins (circle β n T d a) ^ c.val)
      (gapRead β n T d a b (fun s t => q s false t))
      (gapRead β n T d a b (fun s t => q s true t)) =
      ∑ U : Outer n T.val d a b c, exterior β q U := by
  rw [twins_pow]
  let M := twins (circle β n T d a ^ c.val)
  let w (x : Bool → Rect n T.val a b) := gapWeight β (T := T) x
  change pairing M (fun i => ∑ x, w x * gapFace β (fun s t => q s false t) x i)
    (fun i => ∑ y, w y * gapFace β (fun s t => q s true t) y i) = _
  rw [pairing_sum M w w (gapFace β (fun s t => q s false t)) (gapFace β (fun s t => q s true t))]
  simp only [pairing_kernel M (beltWeight β) (beltLeg β false) (beltLeg β true) (twins_circle_entry β n T d a c)]
  rw [← (outerBelt n T d a b c).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [close_belt β _ (fun s t => q s false t) x false V, close_belt β _ (fun s t => q s true t) y true V]
  exact exterior_weight β n T d a b c q x y V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile
end
