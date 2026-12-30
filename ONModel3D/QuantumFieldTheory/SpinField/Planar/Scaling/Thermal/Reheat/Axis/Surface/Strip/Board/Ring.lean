module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ring.Width
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ring
import Mathlib.Tactic.Ring

/-! Open both thermal sheets along the cyclically joined rectangular bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance.Heat.Board
open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable (β : Length.Band)

open scoped Kronecker
open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Loop wrap wrap_d wrap_a dBand aBand ringWidth ring_product pairAt time_next ring_product_oriented
   oriented dSite aSite dSite_next aSite_next dSite_seam aSite_seam oriented_first oriented_last
   Line endpoint lowerSite upperSite lastSite width_prod_last)

theorem wrap_legs (n : ℕ) (T d a : ℕ+) (x y : Loop n T d a) :
    Strip.Board.Layer.legs β n (wrap n T d a x).1 (wrap n T d a y).1 *
        Strip.Board.Layer.legs β n (wrap n T d a x).2 (wrap n T d a y).2 =
      (∏ s, openEdge β (x.1 s) (y.1 s)) * ∏ s, openEdge β (x.2 s) (y.2 s) := by
  let F (u v : Double.Pair n) := Strip.Board.Layer.gram β n u.1 v.1 * Strip.Board.Layer.gram β n u.2 v.2
  let b (x : Loop n T d a) (p : Strip.Flat.Section T (2 * d + 2 * a)) :=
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
  have hd' (s : Bool) : (∏ t, ∏ i, F (x.1 s i t) (y.1 s i t)) = openEdge β (x.1 s) (y.1 s) :=
    Finset.prod_comm
  have ha' (s : Bool) : (∏ t, ∏ i, F (x.2 s i t) (y.2 s i t)) = openEdge β (x.2 s) (y.2 s) :=
    Finset.prod_comm
  rw [Strip.Board.Layer.legs, Strip.Board.Layer.legs, ← Finset.prod_mul_distrib]
  change (∏ p, F (b x p) (b y p)) = _
  rw [ring_product T d a]
  simp only [hd, ha, hd', ha']

def circle (n : ℕ) (T d a : ℕ+) : Matrix (Loop n T d a) (Loop n T d a) ℝ :=
  (flat β n T (2 * d + 2 * a) ⊗ₖ flat β n T (2 * d + 2 * a)).submatrix
    (wrap n T d a) (wrap n T d a)

private theorem flat_factor (n : ℕ) (T w : ℕ+) (x : Flat.Layer n T w) :
    flatWeight β n T w x = (Fintype.card (Flat.Layer n T w) : ℝ)⁻¹ *
      ((∏ p, Strip.Board.Double.bond β n (x p) (x (p + (1, 0)))) *
        (∏ p, Strip.Board.Double.bond β n (x p) (x (p + (0, 1))))) := by
  have hb (u v : Angular.Bits n) :
      Kernel.bond ((β : ℝ) / 2) (Angular.canonical n u) (Angular.canonical n v) ^ 2 =
        Strip.Board.Double.bond β n u v := by
    rw [Strip.Board.Double.bond, Kernel.bond, Kernel.bond, pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [flatWeight, Kernel.half, ← Finset.prod_pow, mul_pow, hb, Finset.prod_mul_distrib]

private theorem flat_pair (n : ℕ) (T d a : ℕ+) (x : Loop n T d a) :
    flatWeight β n T (2 * d + 2 * a) (wrap n T d a x).1 *
        flatWeight β n T (2 * d + 2 * a) (wrap n T d a x).2 =
      (∏ p, Double.mass n * Strip.Board.Double.parallel β n (pairAt n T d a x p)
          (pairAt n T d a x (p + (1, 0)))) *
        (∏ p, Strip.Board.Double.parallel β n (pairAt n T d a x p) (pairAt n T d a x (p + (0, 1)))) := by
  have hm : (∏ _p : Strip.Flat.Section T (2 * d + 2 * a), Double.mass n) =
      ((Fintype.card (Flat.Layer n T (2 * d + 2 * a)) : ℝ)⁻¹)^2 := by
    unfold Flat.Layer
    rw [Fintype.card_fun, Nat.cast_pow, ← inv_pow]
    simp only [Double.mass, Finset.prod_const, Finset.card_univ, ← pow_mul]
    congr 1
    exact Nat.mul_comm _ _
  rw [flat_factor, flat_factor]
  simp only [Strip.Board.Double.parallel, pairAt, Finset.prod_mul_distrib, hm]
  ring

private theorem time_product (n : ℕ) (T d a : ℕ+) (x : Loop n T d a) :
    (∏ p, Double.mass n * Strip.Board.Double.parallel β n (pairAt n T d a x p) (pairAt n T d a x (p + (1, 0)))) =
      (∏ s, ∏ i, Strip.Board.Double.siteWeight β (x.1 s i)) * (∏ s, ∏ i, Strip.Board.Double.siteWeight β (x.2 s i)) := by
  have hd (s : Bool) (i : Fin d.val) (t : Fin T.val) :
      pairAt n T d a x (ZMod.finEquiv T.val t, ringWidth d a (dBand d a s i)) = x.1 s i t :=
    wrap_d n T d a x s i t
  have ha (s : Bool) (i : Fin a.val) (t : Fin T.val) :
      pairAt n T d a x (ZMod.finEquiv T.val t, ringWidth d a (aBand d a s i)) = x.2 s i t :=
    wrap_a n T d a x s i t
  have swap {w : ℕ+} (u : Line n T.val w) :
      (∏ t, ∏ i, Double.mass n * Strip.Board.Double.parallel β n (u i t) (u i (t + 1))) =
        ∏ i, Strip.Board.Double.siteWeight β (u i) :=
    Finset.prod_comm
  rw [ring_product T d a]
  simp only [time_next, hd, ha, swap]

private theorem inside_oriented {n m : ℕ} {w : ℕ+} (s : Bool) (u : Line n m w) :
    inside β (fun i => u (oriented s i)) = inside β u := by
  cases s
  · rfl
  · exact inside_reverse β u

private theorem space_product (n : ℕ) (T d a : ℕ+) (x : Loop n T d a) :
    (∏ p, Strip.Board.Double.parallel β n (pairAt n T d a x p) (pairAt n T d a x (p + (0, 1)))) =
      (∏ s, inside β (x.1 s)) * (∏ s, inside β (x.2 s)) *
        (∏ s, ∏ z, Strip.Board.Double.across β (x.1 s (endpoint d (!z))) (x.2 z (endpoint a s))) := by
  let F (p : Strip.Flat.Section T (2 * d + 2 * a)) :=
    Strip.Board.Double.parallel β n (pairAt n T d a x p) (pairAt n T d a x (p + (0, 1)))
  let E (s z : Bool) := Strip.Board.Double.across β (x.1 s (endpoint d (!z))) (x.2 z (endpoint a s))
  have hd (s : Bool) (i : Fin d.val) (t : Fin T.val) :
      pairAt n T d a x (ZMod.finEquiv T.val t, dSite d a s i) = x.1 s (oriented s i) t :=
    wrap_d n T d a x s (oriented s i) t
  have ha (s : Bool) (i : Fin a.val) (t : Fin T.val) :
      pairAt n T d a x (ZMod.finEquiv T.val t, aSite d a s i) = x.2 s (oriented s i) t :=
    wrap_a n T d a x s (oriented s i) t
  have hdInside (s : Bool) :
      (∏ i : Fin (d.val - 1), ∏ t, F (ZMod.finEquiv T.val t, dSite d a s (lowerSite d i))) =
        inside β (x.1 s) := by
    rw [← inside_oriented β s (x.1 s)]
    change _ = ∏ i : Fin (d.val - 1), Strip.Board.Double.across β
      (x.1 s (oriented s (lowerSite d i))) (x.1 s (oriented s (upperSite d i)))
    simp only [F, Prod.mk_add_mk, add_zero, dSite_next, hd, Strip.Board.Double.across]
  have haInside (s : Bool) :
      (∏ i : Fin (a.val - 1), ∏ t, F (ZMod.finEquiv T.val t, aSite d a s (lowerSite a i))) =
        inside β (x.2 s) := by
    rw [← inside_oriented β s (x.2 s)]
    change _ = ∏ i : Fin (a.val - 1), Strip.Board.Double.across β
      (x.2 s (oriented s (lowerSite a i))) (x.2 s (oriented s (upperSite a i)))
    simp only [F, Prod.mk_add_mk, add_zero, aSite_next, ha, Strip.Board.Double.across]
  have hdSeam (s : Bool) :
      (∏ t, F (ZMod.finEquiv T.val t, dSite d a s (lastSite d))) = E s s := by
    simp only [F, E, Prod.mk_add_mk, add_zero, dSite_seam, hd, ha,
      oriented_first, oriented_last, Strip.Board.Double.across]
  have haSeam (s : Bool) :
      (∏ t, F (ZMod.finEquiv T.val t, aSite d a s (lastSite a))) = E (!s) s := by
    unfold E
    rw [Strip.Board.Double.across_comm]
    simp only [F, Prod.mk_add_mk, add_zero, aSite_seam, hd, ha,
      oriented_first, oriented_last, Strip.Board.Double.across]
  have hdBand (s : Bool) :
      (∏ i, ∏ t, F (ZMod.finEquiv T.val t, dSite d a s i)) = inside β (x.1 s) * E s s := by
    rw [width_prod_last, hdInside, hdSeam]
  have haBand (s : Bool) :
      (∏ i, ∏ t, F (ZMod.finEquiv T.val t, aSite d a s i)) = inside β (x.2 s) * E (!s) s := by
    rw [width_prod_last, haInside, haSeam]
  change (∏ p, F p) = (∏ s, inside β (x.1 s)) * (∏ s, inside β (x.2 s)) * ∏ s, ∏ z, E s z
  rw [ring_product_oriented T d a]
  simp only [hdBand, haBand, Finset.prod_mul_distrib, Fintype.prod_bool, Bool.not_false, Bool.not_true]
  ring

theorem wrap_weight (n : ℕ) (T d a : ℕ+) (x : Loop n T d a) :
    flatWeight β n T (2 * d + 2 * a) (wrap n T d a x).1 *
        flatWeight β n T (2 * d + 2 * a) (wrap n T d a x).2 =
      (∏ s, (∏ i, Strip.Board.Double.siteWeight β (x.1 s i)) * inside β (x.1 s)) *
        (∏ s, (∏ i, Strip.Board.Double.siteWeight β (x.2 s i)) * inside β (x.2 s)) *
        (∏ s, ∏ z, Strip.Board.Double.across β (x.1 s (endpoint d (!z))) (x.2 z (endpoint a s))) := by
  rw [flat_pair, time_product, space_product]
  simp only [Finset.prod_mul_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space
end
