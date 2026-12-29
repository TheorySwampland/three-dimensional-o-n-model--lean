module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Path
import Mathlib.Tactic.Ring

/-! Four consecutive spatial intervals form the periodic section.
Both sheets read the first two intervals forward and the last two backward. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical Kronecker

abbrev Loop (n : ℕ) (T d a : ℕ+) := (Bool → Line n T.val d) × (Bool → Line n T.val a)

abbrev RingSite (d a : ℕ+) := (Fin d.val ⊕ Fin a.val) ⊕ (Fin d.val ⊕ Fin a.val)

def dBand (d a : ℕ+) (s : Bool) (i : Fin d.val) : RingSite d a :=
  if s then Sum.inr (Sum.inl i) else Sum.inl (Sum.inl i)

def aBand (d a : ℕ+) (s : Bool) (i : Fin a.val) : RingSite d a :=
  if s then Sum.inr (Sum.inr i) else Sum.inl (Sum.inr i)

def ringWidth (d a : ℕ+) : RingSite d a ≃ ZMod (2 * d + 2 * a).val :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr Fin.revPerm Fin.revPerm)).trans
    ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
      (finSumFinEquiv.trans
        ((finCongr (show (d.val + a.val) + (d.val + a.val) = (2 * d + 2 * a).val by
          change (d.val + a.val) + (d.val + a.val) = 2 * d.val + 2 * a.val
          omega)).trans (ZMod.finEquiv (2 * d + 2 * a).val).toEquiv)))

def ringIndex (T d a : ℕ+) :
    Fin T.val × RingSite d a ≃ Flat.Section T (2 * d + 2 * a) :=
  (ZMod.finEquiv T.val).toEquiv.prodCongr (ringWidth d a)

def loopTable (n : ℕ) (T d a : ℕ+) :
    Loop n T d a ≃ (Fin T.val × RingSite d a → Double.Pair n) where
  toFun x p :=
    Sum.elim (Sum.elim (fun i => x.1 false i p.1) (fun i => x.2 false i p.1))
      (Sum.elim (fun i => x.1 true i p.1) (fun i => x.2 true i p.1)) p.2
  invFun x := (fun s i t => x (t, dBand d a s i), fun s i t => x (t, aBand d a s i))
  left_inv x := by
    apply Prod.ext
    · funext s i t
      cases s <;> rfl
    · funext s i t
      cases s <;> rfl
  right_inv x := by
    funext ⟨t, i⟩
    rcases i with (i | i) <;> cases i <;> rfl

def wrap (n : ℕ) (T d a : ℕ+) :
    Loop n T d a ≃ (Flat.Layer n T (2 * d + 2 * a) × Flat.Layer n T (2 * d + 2 * a)) :=
  (loopTable n T d a).trans (((ringIndex T d a).arrowCongr (Equiv.refl _)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _))

private theorem wrap_apply (n : ℕ) (T d a : ℕ+) (x : Loop n T d a)
    (p : Fin T.val × RingSite d a) :
    ((wrap n T d a x).1 (ringIndex T d a p), (wrap n T d a x).2 (ringIndex T d a p)) =
      loopTable n T d a x p := by
  change loopTable n T d a x ((ringIndex T d a).symm (ringIndex T d a p)) = _
  rw [Equiv.symm_apply_apply]

theorem wrap_d (n : ℕ) (T d a : ℕ+) (x : Loop n T d a) (s : Bool) (i : Fin d.val) (t : Fin T.val) :
    ((wrap n T d a x).1 (ZMod.finEquiv T.val t, ringWidth d a (dBand d a s i)),
      (wrap n T d a x).2 (ZMod.finEquiv T.val t, ringWidth d a (dBand d a s i))) = x.1 s i t := by
  have he := wrap_apply n T d a x (t, dBand d a s i)
  cases s <;> exact he

theorem wrap_a (n : ℕ) (T d a : ℕ+) (x : Loop n T d a) (s : Bool) (i : Fin a.val) (t : Fin T.val) :
    ((wrap n T d a x).1 (ZMod.finEquiv T.val t, ringWidth d a (aBand d a s i)),
      (wrap n T d a x).2 (ZMod.finEquiv T.val t, ringWidth d a (aBand d a s i))) = x.2 s i t := by
  have he := wrap_apply n T d a x (t, aBand d a s i)
  cases s <;> exact he

theorem ring_product (T d a : ℕ+) (f : Flat.Section T (2 * d + 2 * a) → ℝ) :
    (∏ p, f p) =
      (∏ s : Bool, ∏ t, ∏ i, f (ZMod.finEquiv T.val t, ringWidth d a (dBand d a s i))) *
        (∏ s : Bool, ∏ t, ∏ i, f (ZMod.finEquiv T.val t, ringWidth d a (aBand d a s i))) := by
  have hi (t : Fin T.val) (q : RingSite d a) :
      ringIndex T d a (t, q) = (ZMod.finEquiv T.val t, ringWidth d a q) := rfl
  rw [← Equiv.prod_comp (ringIndex T d a) f]
  simp only [Fintype.prod_prod_type, Fintype.prod_sum_type, hi, Finset.prod_mul_distrib,
    Fintype.prod_bool, dBand, aBand, Bool.false_eq_true, ite_true, ite_false]
  ring

theorem wrap_legs (n : ℕ) (T d a : ℕ+) (x y : Loop n T d a) :
    Layer.legs n (wrap n T d a x).1 (wrap n T d a y).1 *
        Layer.legs n (wrap n T d a x).2 (wrap n T d a y).2 =
      (∏ s, openEdge (x.1 s) (y.1 s)) * ∏ s, openEdge (x.2 s) (y.2 s) := by
  let F (u v : Double.Pair n) := Layer.gram n u.1 v.1 * Layer.gram n u.2 v.2
  let b (x : Loop n T d a) (p : Flat.Section T (2 * d + 2 * a)) :=
    ((wrap n T d a x).1 p, (wrap n T d a x).2 p)
  have hd (s : Bool) (t : Fin T.val) (i : Fin d.val) :
      F (b x (ZMod.finEquiv T.val t, ringWidth d a (dBand d a s i)))
        (b y (ZMod.finEquiv T.val t, ringWidth d a (dBand d a s i))) =
      F (x.1 s i t) (y.1 s i t) :=
    congrArg₂ F (wrap_d n T d a x s i t) (wrap_d n T d a y s i t)
  have ha (s : Bool) (t : Fin T.val) (i : Fin a.val) :
      F (b x (ZMod.finEquiv T.val t, ringWidth d a (aBand d a s i)))
        (b y (ZMod.finEquiv T.val t, ringWidth d a (aBand d a s i))) =
      F (x.2 s i t) (y.2 s i t) :=
    congrArg₂ F (wrap_a n T d a x s i t) (wrap_a n T d a y s i t)
  have hd' (s : Bool) : (∏ t, ∏ i, F (x.1 s i t) (y.1 s i t)) = openEdge (x.1 s) (y.1 s) :=
    Finset.prod_comm
  have ha' (s : Bool) : (∏ t, ∏ i, F (x.2 s i t) (y.2 s i t)) = openEdge (x.2 s) (y.2 s) :=
    Finset.prod_comm
  rw [Layer.legs, Layer.legs, ← Finset.prod_mul_distrib]
  change (∏ p, F (b x p) (b y p)) = _
  rw [ring_product T d a]
  simp only [hd, ha, hd', ha']

def circle (n : ℕ) (T d a : ℕ+) : Matrix (Loop n T d a) (Loop n T d a) ℝ :=
  (flat n T (2 * d + 2 * a) ⊗ₖ flat n T (2 * d + 2 * a)).submatrix
    (wrap n T d a) (wrap n T d a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
