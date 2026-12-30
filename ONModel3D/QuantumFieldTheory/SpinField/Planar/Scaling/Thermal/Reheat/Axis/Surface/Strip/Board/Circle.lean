module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ring.Path
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ring.Path
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Power.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Bound
import Mathlib.Tactic.Ring

/-! The periodic thermal transfer with two open ends has the squared trace and norm bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance.Heat.Board
open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable (β : Length.Band)

open scoped Kronecker
open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Loop wrap Belt slice slice_last rows loopEnd Rect Line Label endpoint lowerSite upperSite
   lastSite vertical chain chain_pow retain)

set_option synthInstance.maxSize 1024

def loopEdge {n : ℕ} {T d a : ℕ+} (x y : Loop n T d a) : ℝ :=
  (∏ s, openEdge β (x.1 s) (y.1 s)) * (∏ s, openEdge β (x.2 s) (y.2 s))

private def loopWeight {n : ℕ} {T d a : ℕ+} (x : Loop n T d a) : ℝ :=
  flatWeight β n T (2 * d + 2 * a) (wrap n T d a x).1 *
    flatWeight β n T (2 * d + 2 * a) (wrap n T d a x).2

private def loopJoin {n : ℕ} {T d a : ℕ+} (x y : Loop n T d a) : ℝ :=
  (∏ s, join β (x.1 s) (y.1 s)) * (∏ s, join β (x.2 s) (y.2 s))

private theorem loop_link {n : ℕ} {T d a : ℕ+} (x y : Loop n T d a) :
    (∑ z, loopEdge β x z * loopEdge β y z) = loopJoin β x y := by
  simp only [loopJoin, ← link, Fintype.prod_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [loopEdge, Finset.prod_mul_distrib]
  ring

private theorem circle_chain (n : ℕ) (T d a : ℕ+) :
    circle β n T d a = chain (loopEdge β (n := n) (T := T) (d := d) (a := a)) (loopWeight β) := by
  let E := wrap n T d a
  let C := flatWeight β n T (2 * d + 2 * a)
  let L := Strip.Board.Layer.legs β n (X := Strip.Flat.Section T (2 * d + 2 * a))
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
    (∏ k, (∏ i, Strip.Board.Double.siteWeight β (U i k)) * inside β (fun i => U i k)) *
      (∏ k : Fin (h.val - 1), join β (fun i => U i (lowerSite h k))
        (fun i => U i (upperSite h k))) = body β U := by
  have hsite : (∏ k, ∏ i, Strip.Board.Double.siteWeight β (U i k)) =
      ∏ i, ∏ k, Strip.Board.Double.siteWeight β (U i k) := Finset.prod_comm
  have hjoin :
      (∏ k : Fin (h.val - 1), join β (fun i => U i (lowerSite h k))
        (fun i => U i (upperSite h k))) = ∏ i, inside β (U i) := Finset.prod_comm
  rw [hjoin]
  simp only [Finset.prod_mul_distrib, hsite, body]

private theorem band_rows {n : ℕ} {T w h : ℕ+} (U : Bool → Rect n T.val w h) :
    (∏ k, ∏ s, (∏ i, Strip.Board.Double.siteWeight β (U s i k)) * inside β (fun i => U s i k)) *
      (∏ k : Fin (h.val - 1), ∏ s, join β (fun i => U s i (lowerSite h k))
        (fun i => U s i (upperSite h k))) = ∏ s, body β (U s) := by
  have hsite : (∏ k, ∏ s, (∏ i, Strip.Board.Double.siteWeight β (U s i k)) * inside β (fun i => U s i k)) =
      ∏ s, ∏ k, (∏ i, Strip.Board.Double.siteWeight β (U s i k)) * inside β (fun i => U s i k) :=
    Finset.prod_comm
  have hjoin :
      (∏ k : Fin (h.val - 1), ∏ s, join β (fun i => U s i (lowerSite h k))
        (fun i => U s i (upperSite h k))) =
      ∏ s, ∏ k : Fin (h.val - 1), join β (fun i => U s i (lowerSite h k))
        (fun i => U s i (upperSite h k)) := Finset.prod_comm
  rw [hsite, hjoin, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => body_rows β (T := T) (U s)

private theorem belt_rows {n : ℕ} {T d a h : ℕ+} (U : Belt n T d a h) :
    (∏ k, loopWeight β (slice U k)) *
      (∏ k : Fin (h.val - 1), loopJoin β (slice U (lowerSite h k)) (slice U (upperSite h k))) =
      Strip.Board.Pillow.Tile.belt β U.1 U.2 := by
  let seam (s z : Bool) (k : Fin h.val) :=
    Strip.Board.Double.across β (U.1 s (endpoint d (!z)) k) (U.2 z (endpoint a s) k)
  have hseam : (∏ k, ∏ s, ∏ z, seam s z k) =
      ∏ s, ∏ z, join β (vertical (U.1 s) (!z)) (vertical (U.2 z) s) := by
    calc
      _ = ∏ s, ∏ k, ∏ z, seam s z k := Finset.prod_comm
      _ = _ := Finset.prod_congr rfl fun s _ => Finset.prod_comm
  have hc :
      (∏ k, loopWeight β (slice U k)) =
        (∏ k, ∏ s, (∏ i, Strip.Board.Double.siteWeight β (U.1 s i k)) * inside β (fun i => U.1 s i k)) *
        (∏ k, ∏ s, (∏ i, Strip.Board.Double.siteWeight β (U.2 s i k)) * inside β (fun i => U.2 s i k)) *
        (∏ k, ∏ s, ∏ z, seam s z k) := by
    simp only [loopWeight, wrap_weight, slice, Finset.prod_mul_distrib, seam]
  have hj :
      (∏ k : Fin (h.val - 1), loopJoin β (slice U (lowerSite h k)) (slice U (upperSite h k))) =
        (∏ k : Fin (h.val - 1), ∏ s, join β (fun i => U.1 s i (lowerSite h k))
          (fun i => U.1 s i (upperSite h k))) *
        (∏ k : Fin (h.val - 1), ∏ s, join β (fun i => U.2 s i (lowerSite h k))
          (fun i => U.2 s i (upperSite h k))) := by
    simp only [loopJoin, slice, Finset.prod_mul_distrib]
  rw [hc, hj, Strip.Board.Pillow.Tile.belt, ← band_rows β (T := T) U.1, ← band_rows β (T := T) U.2, ← hseam]
  ring

theorem circle_pow (n : ℕ) (T d a h : ℕ+) (i j : Loop n T d a) :
    (circle β n T d a ^ h.val) i j =
      ∑ U : Belt n T d a h, Strip.Board.Pillow.Tile.belt β U.1 U.2 * loopEdge β (loopEnd U false) i *
        loopEdge β (loopEnd U true) j := by
  rw [circle_chain]
  refine (chain_pow (loopEdge β) (loopWeight β) h.val h.pos i j).trans ?_
  rw [← Equiv.sum_comp (rows n T d a h)]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hrow (k : Fin h.val) : rows n T d a h U k = slice U k := rfl
  simp only [hrow, loop_link]
  change (∏ k, loopWeight β (slice U k)) * loopEdge β (loopEnd U false) i *
    loopEdge β (slice U (lastSite h)) j *
      (∏ k, loopJoin β (slice U (lowerSite h k)) (slice U (upperSite h k))) = _
  rw [slice_last, ← belt_rows]
  ring

set_option maxHeartbeats 900000 in
theorem circle_data (n : ℕ) (T d a : ℕ+) :
    (circle β n T d a).PosSemidef ∧ ‖circle β n T d a‖ ≤ ‖Strip.Flat.layer β n T (2 * d + 2 * a)‖^2 ∧
      ∀ m : ℕ+, ((circle β n T d a) ^ m.val).trace = Strip.Flat.Z β n m T (2 * d + 2 * a)^2 := by
  obtain ⟨hp, hn, ht⟩ := flat_data β n T (2 * d + 2 * a)
  let F := flat β n T (2 * d + 2 * a)
  let e := (wrap n T d a).symm
  refine ⟨(hp.kronecker hp).submatrix (wrap n T d a), ?_, ?_⟩
  · have he : ‖circle β n T d a‖ = ‖F ⊗ₖ F‖ := Layer.norm_reindex e (F ⊗ₖ F)
    rw [he, pow_two, ← hn]
    exact Heat.kron_norm F F
  · intro m
    calc
      _ = ((F ⊗ₖ F) ^ m.val).trace := Layer.trace_reindex e (F ⊗ₖ F) m.val
      _ = _ := by rw [tensor_power, trace_kronecker, pow_two, ht m]

theorem loop_attach {n : ℕ} {T d a : ℕ+} (x : Loop n T d a)
    (p : Bool → Label n T.val d) (y : Bool → Line n T.val a) :
    (∑ i : Loop n T d a, loopEdge β x i *
      ((∏ t, retain (p t) (i.1 t)) * (∏ z, openEdge β (y z) (i.2 z)))) =
      (∏ t, cover β (p t) (x.1 t)) * (∏ z, join β (x.2 z) (y z)) := by
  simp only [← attach, ← link, Fintype.prod_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [loopEdge, Finset.prod_mul_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space
end
