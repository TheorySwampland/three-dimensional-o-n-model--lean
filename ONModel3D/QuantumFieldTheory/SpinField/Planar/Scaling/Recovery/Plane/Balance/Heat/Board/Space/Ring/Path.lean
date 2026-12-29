module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Attach
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Power.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Bound
import Mathlib.Tactic.Ring

/-! The ring transfer expands into paths of four-band sections. The
paired Gram legs on consecutive sections close to their physical bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

def loopEdge {n : ℕ} {T d a : ℕ+} (x y : Loop n T d a) : ℝ :=
  (∏ s, openEdge (x.1 s) (y.1 s)) * (∏ s, openEdge (x.2 s) (y.2 s))

abbrev Belt (n : ℕ) (T d a h : ℕ+) :=
  (Bool → Rect n T.val d h) × (Bool → Rect n T.val a h)

def loopEnd {n : ℕ} {T d a h : ℕ+} (U : Belt n T d a h) (r : Bool) : Loop n T d a :=
  (fun s => horizontal (U.1 s) r, fun s => horizontal (U.2 s) r)

private def slice {n : ℕ} {T d a h : ℕ+} (U : Belt n T d a h) (k : Fin h.val) : Loop n T d a :=
  (fun s i => U.1 s i k, fun s i => U.2 s i k)

private def rows (n : ℕ) (T d a h : ℕ+) : Belt n T d a h ≃ (Fin h.val → Loop n T d a) where
  toFun := slice
  invFun u := (fun s i k => (u k).1 s i, fun s i k => (u k).2 s i)
  left_inv U := by cases U; rfl
  right_inv u := by funext k; rfl

private theorem slice_last {n : ℕ} {T d a h : ℕ+} (U : Belt n T d a h) :
    slice U (lastSite h) = loopEnd U true := by
  have he : lastSite h = endpoint h true := by
    apply Fin.ext
    change h.val - 1 = (0 : Fin h.val).rev.val
    rw [Fin.val_rev, Fin.val_zero]
  rw [he]
  rfl

private def loopWeight {n : ℕ} {T d a : ℕ+} (x : Loop n T d a) : ℝ :=
  flatWeight n T (2 * d + 2 * a) (wrap n T d a x).1 *
    flatWeight n T (2 * d + 2 * a) (wrap n T d a x).2

private def loopJoin {n : ℕ} {T d a : ℕ+} (x y : Loop n T d a) : ℝ :=
  (∏ s, Space.join (x.1 s) (y.1 s)) * (∏ s, Space.join (x.2 s) (y.2 s))

private theorem loop_link {n : ℕ} {T d a : ℕ+} (x y : Loop n T d a) :
    (∑ z, loopEdge x z * loopEdge y z) = loopJoin x y := by
  simp only [loopJoin, ← link, Fintype.prod_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [loopEdge, Finset.prod_mul_distrib]
  ring

private theorem circle_chain (n : ℕ) (T d a : ℕ+) :
    circle n T d a = chain (loopEdge (n := n) (T := T) (d := d) (a := a)) loopWeight := by
  let E := wrap n T d a
  let C := flatWeight n T (2 * d + 2 * a)
  let L := Layer.legs n (X := Flat.Section T (2 * d + 2 * a))
  ext i j
  calc
    _ = ∑ z : Flat.Layer n T (2 * d + 2 * a) × Flat.Layer n T (2 * d + 2 * a),
        (C z.1 * C z.2) * (L z.1 (E i).1 * L z.2 (E i).2) *
          (L z.1 (E j).1 * L z.2 (E j).2) := by
      simp only [circle, Matrix.submatrix_apply, kroneckerMap_apply, flat, chain, Matrix.of_apply,
        Finset.sum_mul_sum, Fintype.sum_prod_type, E, C, L]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [← E.sum_comp]
      simp only [chain, Matrix.of_apply, loopWeight, loopEdge, ← wrap_legs, E, C, L]

private theorem body_rows {n : ℕ} {T w h : ℕ+} (U : Rect n T.val w h) :
    (∏ k, (∏ i, Double.siteWeight (U i k)) * inside (fun i => U i k)) *
      (∏ k : Fin (h.val - 1), Space.join (fun i => U i (lowerSite h k))
        (fun i => U i (upperSite h k))) = body U := by
  have hsite : (∏ k, ∏ i, Double.siteWeight (U i k)) =
      ∏ i, ∏ k, Double.siteWeight (U i k) := Finset.prod_comm
  have hjoin :
      (∏ k : Fin (h.val - 1), Space.join (fun i => U i (lowerSite h k))
        (fun i => U i (upperSite h k))) = ∏ i, inside (U i) := Finset.prod_comm
  rw [hjoin]
  simp only [Finset.prod_mul_distrib, hsite, body]

private theorem band_rows {n : ℕ} {T w h : ℕ+} (U : Bool → Rect n T.val w h) :
    (∏ k, ∏ s, (∏ i, Double.siteWeight (U s i k)) * inside (fun i => U s i k)) *
      (∏ k : Fin (h.val - 1), ∏ s, Space.join (fun i => U s i (lowerSite h k))
        (fun i => U s i (upperSite h k))) = ∏ s, body (U s) := by
  have hsite : (∏ k, ∏ s, (∏ i, Double.siteWeight (U s i k)) * inside (fun i => U s i k)) =
      ∏ s, ∏ k, (∏ i, Double.siteWeight (U s i k)) * inside (fun i => U s i k) :=
    Finset.prod_comm
  have hjoin :
      (∏ k : Fin (h.val - 1), ∏ s, Space.join (fun i => U s i (lowerSite h k))
        (fun i => U s i (upperSite h k))) =
      ∏ s, ∏ k : Fin (h.val - 1), Space.join (fun i => U s i (lowerSite h k))
        (fun i => U s i (upperSite h k)) := Finset.prod_comm
  rw [hsite, hjoin, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => body_rows (T := T) (U s)

private theorem belt_rows {n : ℕ} {T d a h : ℕ+} (U : Belt n T d a h) :
    (∏ k, loopWeight (slice U k)) *
      (∏ k : Fin (h.val - 1), loopJoin (slice U (lowerSite h k)) (slice U (upperSite h k))) =
      Pillow.Tile.belt U.1 U.2 := by
  let seam (s z : Bool) (k : Fin h.val) :=
    Double.across (U.1 s (endpoint d (!z)) k) (U.2 z (endpoint a s) k)
  have hseam : (∏ k, ∏ s, ∏ z, seam s z k) =
      ∏ s, ∏ z, Space.join (vertical (U.1 s) (!z)) (vertical (U.2 z) s) := by
    calc
      _ = ∏ s, ∏ k, ∏ z, seam s z k := Finset.prod_comm
      _ = _ := Finset.prod_congr rfl fun s _ => Finset.prod_comm
  have hc :
      (∏ k, loopWeight (slice U k)) =
        (∏ k, ∏ s, (∏ i, Double.siteWeight (U.1 s i k)) * inside (fun i => U.1 s i k)) *
        (∏ k, ∏ s, (∏ i, Double.siteWeight (U.2 s i k)) * inside (fun i => U.2 s i k)) *
        (∏ k, ∏ s, ∏ z, seam s z k) := by
    simp only [loopWeight, wrap_weight, slice, Finset.prod_mul_distrib, seam]
  have hj :
      (∏ k : Fin (h.val - 1), loopJoin (slice U (lowerSite h k)) (slice U (upperSite h k))) =
        (∏ k : Fin (h.val - 1), ∏ s, Space.join (fun i => U.1 s i (lowerSite h k))
          (fun i => U.1 s i (upperSite h k))) *
        (∏ k : Fin (h.val - 1), ∏ s, Space.join (fun i => U.2 s i (lowerSite h k))
          (fun i => U.2 s i (upperSite h k))) := by
    simp only [loopJoin, slice, Finset.prod_mul_distrib]
  rw [hc, hj, Pillow.Tile.belt, ← band_rows (T := T) U.1, ← band_rows (T := T) U.2, ← hseam]
  ring

theorem circle_pow (n : ℕ) (T d a h : ℕ+) (i j : Loop n T d a) :
    (circle n T d a ^ h.val) i j =
      ∑ U : Belt n T d a h, Pillow.Tile.belt U.1 U.2 * loopEdge (loopEnd U false) i *
        loopEdge (loopEnd U true) j := by
  rw [circle_chain]
  refine (chain_pow loopEdge loopWeight h.val h.pos i j).trans ?_
  rw [← Equiv.sum_comp (rows n T d a h)]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hrow (k : Fin h.val) : rows n T d a h U k = slice U k := rfl
  simp only [hrow, loop_link]
  change (∏ k, loopWeight (slice U k)) * loopEdge (loopEnd U false) i *
    loopEdge (slice U (lastSite h)) j *
      (∏ k, loopJoin (slice U (lowerSite h k)) (slice U (upperSite h k))) = _
  rw [slice_last, ← belt_rows]
  ring

set_option maxHeartbeats 900000 in
theorem circle_data (n : ℕ) (T d a : ℕ+) :
    (circle n T d a).PosSemidef ∧ ‖circle n T d a‖ ≤ ‖Flat.layer n T (2 * d + 2 * a)‖^2 ∧
      ∀ m : ℕ+, ((circle n T d a) ^ m.val).trace = Flat.Z n m T (2 * d + 2 * a)^2 := by
  obtain ⟨hp, hn, ht⟩ := flat_data n T (2 * d + 2 * a)
  let F := flat n T (2 * d + 2 * a)
  let e := (wrap n T d a).symm
  refine ⟨(hp.kronecker hp).submatrix (wrap n T d a), ?_, ?_⟩
  · have he : ‖circle n T d a‖ = ‖F ⊗ₖ F‖ := Layer.norm_reindex e (F ⊗ₖ F)
    rw [he, pow_two, ← hn]
    exact Heat.kron_norm F F
  · intro m
    calc
      _ = ((F ⊗ₖ F) ^ m.val).trace := Layer.trace_reindex e (F ⊗ₖ F) m.val
      _ = _ := by rw [tensor_power, trace_kronecker, pow_two, ht m]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
