module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Column
import Mathlib.Logic.Equiv.Fin.Basic

/-! The two time columns at each strip site fill one doubled flat
layer. The second copy is read in reverse spatial order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical

abbrev Strip (n : ℕ) (T w : ℕ+) := Fin w.val → Double.Column n T.val

def widthIndex (w : ℕ+) : Fin w.val ⊕ Fin w.val ≃ ZMod (2 * w).val :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans
    (finSumFinEquiv.trans
      ((finCongr (show w.val + w.val = (2 * w).val from (two_mul w.val).symm)).trans
        (ZMod.finEquiv (2 * w).val).toEquiv))

def stripIndex (T w : ℕ+) :
    Fin T.val × (Fin w.val ⊕ Fin w.val) ≃ Flat.Section T (2 * w) :=
  (ZMod.finEquiv T.val).toEquiv.prodCongr (widthIndex w)

def stripTable (n : ℕ) (T w : ℕ+) :
    Strip n T w ≃ (Fin T.val × (Fin w.val ⊕ Fin w.val) → Angular.Bits n) where
  toFun s p := Sum.elim (fun i => (s i p.1).1) (fun i => (s i p.1).2) p.2
  invFun s i t := (s (t, Sum.inl i), s (t, Sum.inr i))
  left_inv _ := rfl
  right_inv s := by
    funext ⟨t, i⟩
    cases i <;> rfl

def spread (n : ℕ) (T w : ℕ+) : Strip n T w ≃ Flat.Layer n T (2 * w) :=
  (stripTable n T w).trans ((stripIndex T w).arrowCongr (Equiv.refl _))

theorem spread_apply (n : ℕ) (T w : ℕ+) (s : Strip n T w)
    (p : Fin T.val × (Fin w.val ⊕ Fin w.val)) :
    spread n T w s (stripIndex T w p) = stripTable n T w s p := by
  change stripTable n T w s ((stripIndex T w).symm (stripIndex T w p)) = _
  rw [Equiv.symm_apply_apply]

theorem spread_left (n : ℕ) (T w : ℕ+) (s : Strip n T w) (i : Fin w.val) (t : Fin T.val) :
    spread n T w s (ZMod.finEquiv T.val t, widthIndex w (Sum.inl i)) = (s i t).1 :=
  spread_apply n T w s (t, Sum.inl i)

theorem spread_right (n : ℕ) (T w : ℕ+) (s : Strip n T w) (i : Fin w.val) (t : Fin T.val) :
    spread n T w s (ZMod.finEquiv T.val t, widthIndex w (Sum.inr i)) = (s i t).2 :=
  spread_apply n T w s (t, Sum.inr i)

theorem strip_product (T w : ℕ+) (f : Flat.Section T (2 * w) → ℝ) :
    (∏ p, f p) =
      ∏ i, ∏ t, f (ZMod.finEquiv T.val t, widthIndex w (Sum.inl i)) *
        f (ZMod.finEquiv T.val t, widthIndex w (Sum.inr i)) := by
  have hl (t : Fin T.val) (i : Fin w.val) : stripIndex T w (t, Sum.inl i) =
      (ZMod.finEquiv T.val t, widthIndex w (Sum.inl i)) := rfl
  have hr (t : Fin T.val) (i : Fin w.val) : stripIndex T w (t, Sum.inr i) =
      (ZMod.finEquiv T.val t, widthIndex w (Sum.inr i)) := rfl
  rw [← Equiv.prod_comp (stripIndex T w) f]
  simp only [Fintype.prod_prod_type, Fintype.prod_sum_type, hl, hr, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun t i => f (ZMod.finEquiv T.val t, widthIndex w (Sum.inl i))),
    Finset.prod_comm (f := fun t i => f (ZMod.finEquiv T.val t, widthIndex w (Sum.inr i)))]

theorem spread_legs (n : ℕ) (T w : ℕ+) (x y : Strip n T w) :
    Layer.legs n (spread n T w x) (spread n T w y) =
      ∏ i, ∏ t, Layer.gram n (x i t).1 (y i t).1 * Layer.gram n (x i t).2 (y i t).2 := by
  unfold Layer.legs
  rw [strip_product T w]
  simp only [spread_left, spread_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
