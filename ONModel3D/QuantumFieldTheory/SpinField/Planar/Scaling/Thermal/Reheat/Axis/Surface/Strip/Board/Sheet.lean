module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Path
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Path
import Mathlib.Tactic.Ring

/-! Spread the thermal strip onto a flat periodic section and expand its transfer powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance.Heat.Board
open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Strip spread strip_product spread_left spread_right mass_product time_next
   lowerSite upperSite widthIndex width_left_next width_right_next width_last_next
   width_first_next width_prod_last width_prod_first lastSite Line Rect rows
   endpoint endpoint_last submatrix_pow vertical horizontal chain_pow)

theorem spread_legs (n : ℕ) (T w : ℕ+) (x y : Strip n T w) :
    Strip.Board.Layer.legs β n (spread n T w x) (spread n T w y) =
      ∏ i, ∏ t, Strip.Board.Layer.gram β n (x i t).1 (y i t).1 * Strip.Board.Layer.gram β n (x i t).2 (y i t).2 := by
  unfold Strip.Board.Layer.legs
  rw [strip_product T w]
  simp only [spread_left, spread_right]

private theorem half_square (n : ℕ) (T w : ℕ+) (x : Flat.Layer n T (2 * w)) :
    Kernel.half (β : ℝ) (Angular.canonical n) (· + (1, 0)) (· + (0, 1)) x ^ 2 =
      (∏ p, Strip.Board.Double.bond β n (x p) (x (p + (1, 0)))) *
        ∏ p, Strip.Board.Double.bond β n (x p) (x (p + (0, 1))) := by
  have hb (a b : Angular.Bits n) :
      Kernel.bond ((β : ℝ) / 2) (Angular.canonical n a) (Angular.canonical n b) ^ 2 =
        Strip.Board.Double.bond β n a b := by
    rw [Strip.Board.Double.bond, Kernel.bond, Kernel.bond, pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [Kernel.half, ← Finset.prod_pow, mul_pow, hb, Finset.prod_mul_distrib]

private theorem time_product (n : ℕ) (T w : ℕ+) (x : Strip n T w) :
    (∏ p, Strip.Board.Double.bond β n (spread n T w x p) (spread n T w x (p + (1, 0)))) =
      ∏ i, ∏ t, Strip.Board.Double.parallel β n (x i t) (x i (t + 1)) := by
  rw [strip_product T w]
  simp only [time_next, spread_left, spread_right, Strip.Board.Double.parallel]

private theorem space_product (n : ℕ) (T w : ℕ+) (x : Strip n T w) :
    (∏ p, Strip.Board.Double.bond β n (spread n T w x p) (spread n T w x (p + (0, 1)))) =
      (∏ i, Strip.Board.Double.across β (x (lowerSite w i)) (x (upperSite w i))) *
        Strip.Board.Double.port β (fun _ => none) (x 0) * Strip.Board.Double.port β (fun _ => none) (x (lastSite w)) := by
  let left (i : Fin w.val) (t : Fin T.val) := Strip.Board.Double.bond β n (x i t).1
    (spread n T w x (ZMod.finEquiv T.val t, widthIndex w (Sum.inl i) + 1))
  let right (i : Fin w.val) (t : Fin T.val) := Strip.Board.Double.bond β n (x i t).2
    (spread n T w x (ZMod.finEquiv T.val t, widthIndex w (Sum.inr i) + 1))
  have hl (i : Fin (w.val - 1)) (t : Fin T.val) :
      left (lowerSite w i) t = Strip.Board.Double.bond β n (x (lowerSite w i) t).1 (x (upperSite w i) t).1 := by
    simp only [left, width_left_next, spread_left]
  have hr (i : Fin (w.val - 1)) (t : Fin T.val) :
      right (upperSite w i) t = Strip.Board.Double.bond β n (x (lowerSite w i) t).2 (x (upperSite w i) t).2 := by
    simp only [right, width_right_next, spread_right, Strip.Board.Double.bond_comm]
  have hLast : (∏ t, left (lastSite w) t) = Strip.Board.Double.port β (fun _ => none) (x (lastSite w)) := by
    simp only [left, width_last_next, spread_right, Strip.Board.Double.port, Strip.Board.Double.endWeight]
  have hFirst : (∏ t, right 0 t) = Strip.Board.Double.port β (fun _ => none) (x 0) := by
    simp only [right, width_first_next, spread_left, Strip.Board.Double.port, Strip.Board.Double.endWeight, Strip.Board.Double.bond_comm]
  have hAcross :
      (∏ i, ∏ t, left (lowerSite w i) t * right (upperSite w i) t) =
        ∏ i, Strip.Board.Double.across β (x (lowerSite w i)) (x (upperSite w i)) := by
    simp only [hl, hr, Strip.Board.Double.across, Strip.Board.Double.parallel]
  rw [strip_product T w]
  simp only [Prod.mk_add_mk, add_zero, spread_left, spread_right]
  change (∏ i, ∏ t, left i t * right i t) = _
  rw [← hAcross]
  simp only [Finset.prod_mul_distrib]
  rw [width_prod_last w (fun i => ∏ t, left i t),
    width_prod_first w (fun i => ∏ t, right i t), hLast, hFirst]
  ring

theorem spread_weight (n : ℕ) (T w : ℕ+) (x : Strip n T w) :
    flatWeight β n T (2 * w) (spread n T w x) =
      (∏ i, Strip.Board.Double.siteWeight β (x i)) *
        (∏ i, Strip.Board.Double.across β (x (lowerSite w i)) (x (upperSite w i))) *
        Strip.Board.Double.port β (fun _ => none) (x 0) * Strip.Board.Double.port β (fun _ => none) (x (lastSite w)) := by
  have hsite : (∏ _i : Fin w.val, ∏ _t : Fin T.val, Double.mass n) *
      (∏ i, ∏ t, Strip.Board.Double.parallel β n (x i t) (x i (t + 1))) =
        ∏ i, Strip.Board.Double.siteWeight β (x i) := by
    simp only [Strip.Board.Double.siteWeight, Finset.prod_mul_distrib]
  rw [flatWeight, half_square, mass_product, time_product, space_product, ← hsite]
  ring

def openEdge {n m : ℕ} {w : ℕ+} (u v : Line n m w) : ℝ :=
  ∏ i, ∏ t, Strip.Board.Layer.gram β n (u i t).1 (v i t).1 * Strip.Board.Layer.gram β n (u i t).2 (v i t).2

def cylinder {n m : ℕ} [NeZero m] {w h : ℕ+} (u : Rect n m w h) : ℝ :=
  body β u * idle β (vertical u false) * idle β (vertical u true)

def strip (n : ℕ) (T w : ℕ+) : Matrix (Strip n T w) (Strip n T w) ℝ :=
  (flat β n T (2 * w)).submatrix (spread n T w) (spread n T w)

private theorem legs_join (n : ℕ) (T w : ℕ+) (a b : Line n T.val w) :
    (∑ y : Flat.Layer n T (2 * w),
      Strip.Board.Layer.legs β n (spread n T w a) y * Strip.Board.Layer.legs β n (spread n T w b) y) = join β a b := by
  have h := Strip.Board.Layer.legs_eq β n (spread n T w a) (spread n T w b)
  refine ((Finset.sum_congr ?_ (fun _ _ => rfl)).trans h).trans ?_
  · ext y
    simp only [Finset.mem_univ]
  · unfold Kernel.vertical
    rw [strip_product T w]
    simp only [spread_left, spread_right, join, Strip.Board.Double.across, Strip.Board.Double.parallel, Strip.Board.Double.bond]

private theorem cylinder_rows (n : ℕ) (T w h : ℕ+) (u : Rect n T.val w h) :
    (∏ k, flatWeight β n T (2 * w) (spread n T w (fun i => u i k))) *
      (∏ k, join β (fun i => u i (lowerSite h k)) (fun i => u i (upperSite h k))) = cylinder β u := by
  have hcol : (∏ k, ∏ i, Strip.Board.Double.siteWeight β (u i k)) =
      ∏ i, ∏ k, Strip.Board.Double.siteWeight β (u i k) := Finset.prod_comm
  have hinterior :
      (∏ k, ∏ i : Fin (w.val - 1), Strip.Board.Double.across β (u (lowerSite w i) k) (u (upperSite w i) k)) =
        ∏ k, inside β (fun i => u i k) := rfl
  have hadjacent :
      (∏ k, join β (fun i => u i (lowerSite h k)) (fun i => u i (upperSite h k))) =
        ∏ i, inside β (u i) := Finset.prod_comm
  rw [hadjacent]
  simp only [spread_weight, Finset.prod_mul_distrib, hcol, hinterior,
    cylinder, body, idle, cover, vertical, endpoint_last, show endpoint w false = 0 from rfl]
  ring

theorem strip_pow (n : ℕ) (T w h : ℕ+) (i j : Strip n T w) :
    (strip β n T w ^ h.val) i j =
      ∑ u : Rect n T.val w h, cylinder β u * openEdge β (horizontal u false) i *
        openEdge β (horizontal u true) j := by
  rw [strip, submatrix_pow (spread n T w)]
  change (flat β n T (2 * w) ^ h.val) (spread n T w i) (spread n T w j) = _
  refine (chain_pow (Strip.Board.Layer.legs β n) (flatWeight β n T (2 * w)) h.val h.pos _ _).trans ?_
  rw [← Equiv.sum_comp (rows n T w h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hrow (k : Fin h.val) : rows n T w h u k = spread n T w (fun a => u a k) := rfl
  have hedge (a b : Strip n T w) :
      Strip.Board.Layer.legs β n (spread n T w a) (spread n T w b) = openEdge β a b :=
    spread_legs β n T w a b
  simp only [hrow, hedge, legs_join]
  change
    (∏ k, flatWeight β n T (2 * w) (spread n T w (fun a => u a k))) *
        openEdge β (horizontal u false) i * openEdge β (fun a => u a (lastSite h)) j *
        (∏ k, join β (fun a => u a (lowerSite h k)) (fun a => u a (upperSite h k))) = _
  have he : (fun a => u a (lastSite h)) = horizontal u true :=
    funext fun a => congrArg (u a) (endpoint_last h).symm
  rw [he, ← cylinder_rows]
  ring

theorem strip_data (n : ℕ) (T w : ℕ+) :
    (strip β n T w).PosSemidef ∧ ‖strip β n T w‖ = ‖Strip.Flat.layer β n T (2 * w)‖ ∧
      ∀ m : ℕ+, ((strip β n T w) ^ m.val).trace = Strip.Flat.Z β n m T (2 * w) := by
  obtain ⟨hp, hn, ht⟩ := flat_data β n T (2 * w)
  let e := (spread n T w).symm
  have hn' : ‖strip β n T w‖ = ‖flat β n T (2 * w)‖ :=
    Layer.norm_reindex e (flat β n T (2 * w))
  have ht' (m : ℕ) : ((strip β n T w) ^ m).trace = ((flat β n T (2 * w)) ^ m).trace :=
    Layer.trace_reindex e (flat β n T (2 * w)) m
  exact ⟨hp.submatrix (spread n T w), hn'.trans hn, fun m => (ht' m.val).trans (ht m)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space
end
