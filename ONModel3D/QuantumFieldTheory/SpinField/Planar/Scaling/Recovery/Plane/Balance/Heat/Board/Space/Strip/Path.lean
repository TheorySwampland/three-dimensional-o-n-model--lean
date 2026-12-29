module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Rect
import Mathlib.Tactic.Ring

/-! A spatial slab is a path of strip transfers. Its two spatial seams
are closed and its endpoints retain the two open Gram legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical Matrix.Norms.L2Operator

def openEdge {n m : ℕ} {w : ℕ+} (u v : Line n m w) : ℝ :=
  ∏ i, ∏ t, Layer.gram n (u i t).1 (v i t).1 * Layer.gram n (u i t).2 (v i t).2

def cylinder {n m : ℕ} [NeZero m] {w h : ℕ+} (u : Rect n m w h) : ℝ :=
  body u * idle (vertical u false) * idle (vertical u true)

def strip (n : ℕ) (T w : ℕ+) : Matrix (Strip n T w) (Strip n T w) ℝ :=
  (flat n T (2 * w)).submatrix (spread n T w) (spread n T w)

private def rows (n : ℕ) (T w h : ℕ+) :
    Rect n T.val w h ≃ (Fin h.val → Flat.Layer n T (2 * w)) where
  toFun u k := spread n T w (fun i => u i k)
  invFun f i k := (spread n T w).symm (f k) i
  left_inv u := funext fun i => funext fun k =>
    congrFun ((spread n T w).symm_apply_apply (fun j => u j k)) i
  right_inv f := funext fun k => (spread n T w).apply_symm_apply (f k)

private theorem legs_join (n : ℕ) (T w : ℕ+) (a b : Line n T.val w) :
    (∑ y : Flat.Layer n T (2 * w),
      Layer.legs n (spread n T w a) y * Layer.legs n (spread n T w b) y) = join a b := by
  have h := Layer.legs_eq n (spread n T w a) (spread n T w b)
  refine ((Finset.sum_congr ?_ (fun _ _ => rfl)).trans h).trans ?_
  · ext y
    simp only [Finset.mem_univ]
  · unfold Kernel.vertical
    rw [strip_product T w]
    simp only [spread_left, spread_right, join, Double.across, Double.parallel, Double.bond]

private theorem endpoint_last (h : ℕ+) : endpoint h true = lastSite h := by
  apply Fin.ext
  change (0 : Fin h.val).rev.val = h.val - 1
  rw [Fin.val_rev, Fin.val_zero]

private theorem cylinder_rows (n : ℕ) (T w h : ℕ+) (u : Rect n T.val w h) :
    (∏ k, flatWeight n T (2 * w) (spread n T w (fun i => u i k))) *
      (∏ k, join (fun i => u i (lowerSite h k)) (fun i => u i (upperSite h k))) = cylinder u := by
  have hcol : (∏ k, ∏ i, Double.siteWeight (u i k)) =
      ∏ i, ∏ k, Double.siteWeight (u i k) := Finset.prod_comm
  have hinterior :
      (∏ k, ∏ i : Fin (w.val - 1), Double.across (u (lowerSite w i) k) (u (upperSite w i) k)) =
        ∏ k, inside (fun i => u i k) := rfl
  have hadjacent :
      (∏ k, join (fun i => u i (lowerSite h k)) (fun i => u i (upperSite h k))) =
        ∏ i, inside (u i) := Finset.prod_comm
  rw [hadjacent]
  simp only [spread_weight, Finset.prod_mul_distrib, hcol, hinterior,
    cylinder, body, idle, cover, vertical, endpoint_last, show endpoint w false = 0 from rfl]
  ring

private theorem submatrix_pow {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (M : Matrix B B ℝ) (m : ℕ) :
    (M.submatrix e e) ^ m = (M ^ m).submatrix e e :=
  (map_pow (Matrix.reindexAlgEquiv ℝ ℝ e.symm) M m).symm

theorem strip_pow (n : ℕ) (T w h : ℕ+) (i j : Strip n T w) :
    (strip n T w ^ h.val) i j =
      ∑ u : Rect n T.val w h, cylinder u * openEdge (horizontal u false) i *
        openEdge (horizontal u true) j := by
  rw [strip, submatrix_pow (spread n T w)]
  change (flat n T (2 * w) ^ h.val) (spread n T w i) (spread n T w j) = _
  refine (chain_pow (Layer.legs n) (flatWeight n T (2 * w)) h.val h.pos _ _).trans ?_
  rw [← Equiv.sum_comp (rows n T w h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hrow (k : Fin h.val) : rows n T w h u k = spread n T w (fun a => u a k) := rfl
  have hedge (a b : Strip n T w) :
      Layer.legs n (spread n T w a) (spread n T w b) = openEdge a b :=
    spread_legs n T w a b
  simp only [hrow, hedge, legs_join]
  change
    (∏ k, flatWeight n T (2 * w) (spread n T w (fun a => u a k))) *
        openEdge (horizontal u false) i * openEdge (fun a => u a (lastSite h)) j *
        (∏ k, join (fun a => u a (lowerSite h k)) (fun a => u a (upperSite h k))) = _
  have he : (fun a => u a (lastSite h)) = horizontal u true :=
    funext fun a => congrArg (u a) (endpoint_last h).symm
  rw [he, ← cylinder_rows]
  ring

theorem strip_data (n : ℕ) (T w : ℕ+) :
    (strip n T w).PosSemidef ∧ ‖strip n T w‖ = ‖Flat.layer n T (2 * w)‖ ∧
      ∀ m : ℕ+, ((strip n T w) ^ m.val).trace = Flat.Z n m T (2 * w) := by
  obtain ⟨hp, hn, ht⟩ := flat_data n T (2 * w)
  let e := (spread n T w).symm
  have hn' : ‖strip n T w‖ = ‖flat n T (2 * w)‖ :=
    Layer.norm_reindex e (flat n T (2 * w))
  have ht' (m : ℕ) : ((strip n T w) ^ m).trace = ((flat n T (2 * w)) ^ m).trace :=
    Layer.trace_reindex e (flat n T (2 * w)) m
  exact ⟨hp.submatrix (spread n T w), hn'.trans hn, fun m => (ht' m.val).trans (ht m)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
