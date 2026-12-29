module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ring.Width
import Mathlib.Tactic.Ring

/-! The weight of the two flat sheets factors into the periodic time
columns, the interior of each spatial band, and the four seams. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical

private def pairAt (n : ℕ) (T d a : ℕ+) (x : Loop n T d a)
    (p : Flat.Section T (2 * d + 2 * a)) : Double.Pair n :=
  ((wrap n T d a x).1 p, (wrap n T d a x).2 p)

private theorem flat_factor (n : ℕ) (T w : ℕ+) (x : Flat.Layer n T w) :
    flatWeight n T w x = (Fintype.card (Flat.Layer n T w) : ℝ)⁻¹ *
      ((∏ p, Double.bond n (x p) (x (p + (1, 0)))) *
        (∏ p, Double.bond n (x p) (x (p + (0, 1))))) := by
  have hb (u v : Angular.Bits n) :
      Kernel.bond (betaChi / 2) (Angular.canonical n u) (Angular.canonical n v) ^ 2 =
        Double.bond n u v := by
    rw [Double.bond, Kernel.bond, Kernel.bond, pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [flatWeight, Kernel.half, ← Finset.prod_pow, mul_pow, hb, Finset.prod_mul_distrib]

private theorem flat_pair (n : ℕ) (T d a : ℕ+) (x : Loop n T d a) :
    flatWeight n T (2 * d + 2 * a) (wrap n T d a x).1 *
        flatWeight n T (2 * d + 2 * a) (wrap n T d a x).2 =
      (∏ p, Double.mass n * Double.parallel n (pairAt n T d a x p)
          (pairAt n T d a x (p + (1, 0)))) *
        (∏ p, Double.parallel n (pairAt n T d a x p) (pairAt n T d a x (p + (0, 1)))) := by
  have hm : (∏ _p : Flat.Section T (2 * d + 2 * a), Double.mass n) =
      ((Fintype.card (Flat.Layer n T (2 * d + 2 * a)) : ℝ)⁻¹)^2 := by
    unfold Flat.Layer
    rw [Fintype.card_fun, Nat.cast_pow, ← inv_pow]
    simp only [Double.mass, Finset.prod_const, Finset.card_univ, ← pow_mul]
    congr 1
    exact Nat.mul_comm _ _
  rw [flat_factor, flat_factor]
  simp only [Double.parallel, pairAt, Finset.prod_mul_distrib, hm]
  ring

private theorem time_next (T w : ℕ+) (t : Fin T.val) (z : ZMod w.val) :
    ((ZMod.finEquiv T.val t, z) : Flat.Section T w) + (1, 0) =
      (ZMod.finEquiv T.val (t + 1), z) := by
  apply Prod.ext
  · change ZMod.finEquiv T.val t + 1 = ZMod.finEquiv T.val (t + 1)
    simp only [map_add, map_one]
  · exact add_zero z

private theorem time_product (n : ℕ) (T d a : ℕ+) (x : Loop n T d a) :
    (∏ p, Double.mass n * Double.parallel n (pairAt n T d a x p) (pairAt n T d a x (p + (1, 0)))) =
      (∏ s, ∏ i, Double.siteWeight (x.1 s i)) * (∏ s, ∏ i, Double.siteWeight (x.2 s i)) := by
  have hd (s : Bool) (i : Fin d.val) (t : Fin T.val) :
      pairAt n T d a x (ZMod.finEquiv T.val t, ringWidth d a (dBand d a s i)) = x.1 s i t :=
    wrap_d n T d a x s i t
  have ha (s : Bool) (i : Fin a.val) (t : Fin T.val) :
      pairAt n T d a x (ZMod.finEquiv T.val t, ringWidth d a (aBand d a s i)) = x.2 s i t :=
    wrap_a n T d a x s i t
  have swap {w : ℕ+} (u : Line n T.val w) :
      (∏ t, ∏ i, Double.mass n * Double.parallel n (u i t) (u i (t + 1))) =
        ∏ i, Double.siteWeight (u i) :=
    Finset.prod_comm
  rw [ring_product T d a]
  simp only [time_next, hd, ha, swap]

private theorem product_oriented {w : ℕ+} (s : Bool) (f : Fin w.val → ℝ) :
    (∏ i, f i) = ∏ i, f (oriented s i) := by
  cases s
  · rfl
  · exact (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin w.val)) f).symm

private theorem ring_product_oriented (T d a : ℕ+) (f : Flat.Section T (2 * d + 2 * a) → ℝ) :
    (∏ p, f p) =
      (∏ s : Bool, ∏ i, ∏ t, f (ZMod.finEquiv T.val t, dSite d a s i)) *
        (∏ s : Bool, ∏ i, ∏ t, f (ZMod.finEquiv T.val t, aSite d a s i)) := by
  have hd (s : Bool) :
      (∏ t, ∏ i, f (ZMod.finEquiv T.val t, ringWidth d a (dBand d a s i))) =
        ∏ i, ∏ t, f (ZMod.finEquiv T.val t, dSite d a s i) := by
    calc
      _ = (∏ t, ∏ i, f (ZMod.finEquiv T.val t, dSite d a s i)) :=
        Finset.prod_congr rfl fun t _ => product_oriented s _
      _ = _ := Finset.prod_comm
  have ha (s : Bool) :
      (∏ t, ∏ i, f (ZMod.finEquiv T.val t, ringWidth d a (aBand d a s i))) =
        ∏ i, ∏ t, f (ZMod.finEquiv T.val t, aSite d a s i) := by
    calc
      _ = (∏ t, ∏ i, f (ZMod.finEquiv T.val t, aSite d a s i)) :=
        Finset.prod_congr rfl fun t _ => product_oriented s _
      _ = _ := Finset.prod_comm
  rw [ring_product T d a]
  simp only [hd, ha]

private theorem inside_oriented {n m : ℕ} {w : ℕ+} (s : Bool) (u : Line n m w) :
    inside (fun i => u (oriented s i)) = inside u := by
  cases s
  · rfl
  · exact inside_reverse u

private theorem space_product (n : ℕ) (T d a : ℕ+) (x : Loop n T d a) :
    (∏ p, Double.parallel n (pairAt n T d a x p) (pairAt n T d a x (p + (0, 1)))) =
      (∏ s, inside (x.1 s)) * (∏ s, inside (x.2 s)) *
        (∏ s, ∏ z, Double.across (x.1 s (endpoint d (!z))) (x.2 z (endpoint a s))) := by
  let F (p : Flat.Section T (2 * d + 2 * a)) :=
    Double.parallel n (pairAt n T d a x p) (pairAt n T d a x (p + (0, 1)))
  let E (s z : Bool) := Double.across (x.1 s (endpoint d (!z))) (x.2 z (endpoint a s))
  have hd (s : Bool) (i : Fin d.val) (t : Fin T.val) :
      pairAt n T d a x (ZMod.finEquiv T.val t, dSite d a s i) = x.1 s (oriented s i) t :=
    wrap_d n T d a x s (oriented s i) t
  have ha (s : Bool) (i : Fin a.val) (t : Fin T.val) :
      pairAt n T d a x (ZMod.finEquiv T.val t, aSite d a s i) = x.2 s (oriented s i) t :=
    wrap_a n T d a x s (oriented s i) t
  have hdInside (s : Bool) :
      (∏ i : Fin (d.val - 1), ∏ t, F (ZMod.finEquiv T.val t, dSite d a s (lowerSite d i))) =
        inside (x.1 s) := by
    rw [← inside_oriented s (x.1 s)]
    change _ = ∏ i : Fin (d.val - 1), Double.across
      (x.1 s (oriented s (lowerSite d i))) (x.1 s (oriented s (upperSite d i)))
    simp only [F, Prod.mk_add_mk, add_zero, dSite_next, hd, Double.across]
  have haInside (s : Bool) :
      (∏ i : Fin (a.val - 1), ∏ t, F (ZMod.finEquiv T.val t, aSite d a s (lowerSite a i))) =
        inside (x.2 s) := by
    rw [← inside_oriented s (x.2 s)]
    change _ = ∏ i : Fin (a.val - 1), Double.across
      (x.2 s (oriented s (lowerSite a i))) (x.2 s (oriented s (upperSite a i)))
    simp only [F, Prod.mk_add_mk, add_zero, aSite_next, ha, Double.across]
  have hdSeam (s : Bool) :
      (∏ t, F (ZMod.finEquiv T.val t, dSite d a s (lastSite d))) = E s s := by
    simp only [F, E, Prod.mk_add_mk, add_zero, dSite_seam, hd, ha,
      oriented_first, oriented_last, Double.across]
  have haSeam (s : Bool) :
      (∏ t, F (ZMod.finEquiv T.val t, aSite d a s (lastSite a))) = E (!s) s := by
    unfold E
    rw [Double.across_comm]
    simp only [F, Prod.mk_add_mk, add_zero, aSite_seam, hd, ha,
      oriented_first, oriented_last, Double.across]
  have hdBand (s : Bool) :
      (∏ i, ∏ t, F (ZMod.finEquiv T.val t, dSite d a s i)) = inside (x.1 s) * E s s := by
    rw [width_prod_last, hdInside, hdSeam]
  have haBand (s : Bool) :
      (∏ i, ∏ t, F (ZMod.finEquiv T.val t, aSite d a s i)) = inside (x.2 s) * E (!s) s := by
    rw [width_prod_last, haInside, haSeam]
  change (∏ p, F p) = (∏ s, inside (x.1 s)) * (∏ s, inside (x.2 s)) * ∏ s, ∏ z, E s z
  rw [ring_product_oriented T d a]
  simp only [hdBand, haBand, Finset.prod_mul_distrib, Fintype.prod_bool, Bool.not_false, Bool.not_true]
  ring

theorem wrap_weight (n : ℕ) (T d a : ℕ+) (x : Loop n T d a) :
    flatWeight n T (2 * d + 2 * a) (wrap n T d a x).1 *
        flatWeight n T (2 * d + 2 * a) (wrap n T d a x).2 =
      (∏ s, (∏ i, Double.siteWeight (x.1 s i)) * inside (x.1 s)) *
        (∏ s, (∏ i, Double.siteWeight (x.2 s i)) * inside (x.2 s)) *
        (∏ s, ∏ z, Double.across (x.1 s (endpoint d (!z))) (x.2 z (endpoint a s))) := by
  rw [flat_pair, time_product, space_product]
  simp only [Finset.prod_mul_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
