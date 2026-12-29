module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Gap.Attach
import Mathlib.Tactic.Ring

/-! The two gap reads, joined by the two periodic ring transfers,
sum over the complementary rectangular pieces of the pillow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Space
open scoped Classical

set_option synthInstance.maxSize 2048

private def gapWeight {n : ℕ} {T a b : ℕ+} (x : Bool → Rect n T.val a b) : ℝ :=
  ∏ z, cylinder (x z)

private def gapFace {n : ℕ} {T d a b : ℕ+} (p : Bool → Bool → Label n T.val d)
    (x : Bool → Rect n T.val a b) (i : Bool → Loop n T d a) : ℝ :=
  ∏ s, (∏ t, retain (p s t) ((i s).1 t)) * (∏ z, openEdge (horizontal (x z) (!s)) ((i s).2 z))

def gapRead (n : ℕ) (T d a b : ℕ+) (p : Bool → Bool → Label n T.val d)
    (i : Bool → Loop n T d a) : ℝ :=
  ∑ x : Bool → Rect n T.val a b, (∏ z, cylinder (x z)) *
    ∏ s, (∏ t, retain (p s t) ((i s).1 t)) *
      (∏ z, openEdge (horizontal (x z) (!s)) ((i s).2 z))

private def beltWeight {n : ℕ} {T d a c : ℕ+} (V : Bool → Belt n T d a c) : ℝ :=
  ∏ s, belt (V s).1 (V s).2

private def beltLeg {n : ℕ} {T d a c : ℕ+} (r : Bool) (V : Bool → Belt n T d a c)
    (i : Bool → Loop n T d a) : ℝ :=
  ∏ s, loopEdge (loopEnd (V s) r) (i s)

private def beltClose {n : ℕ} {T d a b c : ℕ+} (p : Bool → Bool → Label n T.val d)
    (x : Bool → Rect n T.val a b) (r : Bool) (V : Bool → Belt n T d a c) : ℝ :=
  ∏ s, (∏ t, cover (p s t) ((loopEnd (V s) r).1 t)) *
    (∏ z, Space.join ((loopEnd (V s) r).2 z) (horizontal (x z) (!s)))

private def outerBelt (n : ℕ) (T d a b c : ℕ+) :
    ((Bool → Rect n T.val a b) × (Bool → Rect n T.val a b) × (Bool → Belt n T d a c)) ≃
      Outer n T.val d a b c where
  toFun z := (fun r => if r then z.2.1 else z.1, (fun s => (z.2.2 s).1), fun s => (z.2.2 s).2)
  invFun U := (U.1 false, U.1 true, fun s => (U.2.1 s, U.2.2 s))
  left_inv z := by rcases z with ⟨x, y, V⟩; rfl
  right_inv U := by
    apply Prod.ext
    · funext r
      cases r <;> rfl
    · rfl

set_option maxHeartbeats 1000000 in
private theorem twins_circle_entry (n : ℕ) (T d a c : ℕ+) (i j : Bool → Loop n T d a) :
    twins (circle n T d a ^ c.val) i j =
      ∑ V : Bool → Belt n T d a c, beltWeight V * beltLeg false V i * beltLeg true V j := by
  change (∏ s, (circle n T d a ^ c.val) (i s) (j s)) = _
  simp only [circle_pow, beltWeight, beltLeg, ← Finset.prod_mul_distrib, Fintype.prod_sum]

set_option maxHeartbeats 1000000 in
private theorem close_belt {n : ℕ} {T d a b c : ℕ+} (I : Fintype (Bool → Loop n T d a))
    (p : Bool → Bool → Label n T.val d) (x : Bool → Rect n T.val a b) (r : Bool)
    (V : Bool → Belt n T d a c) :
    (@Finset.univ (Bool → Loop n T d a) I).sum (fun i => beltLeg r V i * gapFace p x i) =
      beltClose p x r V := by
  let f (s : Bool) (i : Loop n T d a) := loopEdge (loopEnd (V s) r) i *
    ((∏ t, retain (p s t) (i.1 t)) * (∏ z, openEdge (horizontal (x z) (!s)) (i.2 z)))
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
    gapWeight (T := T) x * gapWeight (T := T) y *
        ((beltWeight V * beltClose (fun s t => q s false t) x false V) *
          beltClose (fun s t => q s true t) y true V) =
      exterior q (outerBelt n T d a b c (x, y, V)) := by
  have hclose (p : Bool → Bool → Label n T.val d) (g : Bool → Rect n T.val a b) (r : Bool) :
      beltClose p g r V =
        (∏ s, ∏ t, cover (p s t) (horizontal ((V s).1 t) r)) *
        (∏ s, ∏ z, Space.join (horizontal (g z) (!s)) (horizontal ((V s).2 z) r)) := by
    rw [beltClose, Finset.prod_mul_distrib]
    apply congrArg (fun B => (∏ s, ∏ t, cover (p s t) (horizontal ((V s).1 t) r)) * B)
    exact Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun z _ => Space.join_comm _ _
  rw [hclose, hclose]
  simp only [gapWeight, beltWeight, outerBelt, exterior, opening,
    Fintype.prod_bool, Bool.not_false, Bool.not_true]
  ac_rfl

set_option maxHeartbeats 2000000 in
theorem gap_pairing (n : ℕ) (T d a b c : ℕ+) (q : Marks n T.val d) :
    pairing (twins (circle n T d a) ^ c.val)
      (gapRead n T d a b (fun s t => q s false t))
      (gapRead n T d a b (fun s t => q s true t)) =
      ∑ U : Outer n T.val d a b c, exterior q U := by
  rw [twins_pow]
  let M := twins (circle n T d a ^ c.val)
  let w (x : Bool → Rect n T.val a b) := gapWeight (T := T) x
  change pairing M (fun i => ∑ x, w x * gapFace (fun s t => q s false t) x i)
    (fun i => ∑ y, w y * gapFace (fun s t => q s true t) y i) = _
  rw [pairing_sum M w w (gapFace (fun s t => q s false t)) (gapFace (fun s t => q s true t))]
  simp only [pairing_kernel M beltWeight (beltLeg false) (beltLeg true) (twins_circle_entry n T d a c)]
  rw [← (outerBelt n T d a b c).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [close_belt _ (fun s t => q s false t) x false V, close_belt _ (fun s t => q s true t) y true V]
  exact exterior_weight n T d a b c q x y V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
