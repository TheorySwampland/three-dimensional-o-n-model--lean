module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Uniform

/-!
# Separating the direct contraction of the two stress endpoints

The matching containing the edge between the two prescribed endpoints
cannot connect either of them to a spectator. Its spectator weight is
independent of the center. All remaining matchings avoid the mutual edge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Slice.Leg
open Pairing Finset

section
variable {ι : Type} [LinearOrder ι]

/-- Remove the edge from the first endpoint to the second. -/
def across (a b : ι) (C : ι → ι → ℝ) (i j : ι) : ℝ :=
  if i = a ∧ j = b then 0 else C i j

/-- Keep the direct endpoint edge and the spectator edges. -/
def direct (a b : ι) (C : ι → ι → ℝ) (i j : ι) : ℝ :=
  if i = a then if j = b then C i j else 0 else if i = b then 0 else C i j

theorem pairSum_split (C : ι → ι → ℝ) {s : Finset ι} {a : ι} (ha : a ∈ s)
    (hmin : ∀ i ∈ s, a ≤ i) (b : ι) :
    pairSum C s = pairSum (across a b C) s + pairSum (direct a b C) s := by
  rw [pairSum_step C ha hmin, pairSum_step _ ha hmin, pairSum_step _ ha hmin,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = b
  · subst j
    have he : pairSum C ((s.erase a).erase b) =
        pairSum (direct a b C) ((s.erase a).erase b) := by
      refine pairSum_congr _ fun i hi k _ => ?_
      simp only [direct, ite_eq_right (mem_erase.mp (mem_erase.mp hi).2).1, ite_eq_right (mem_erase.mp hi).1]
    rw [he]
    simp [direct, across]
  · have he : pairSum C ((s.erase a).erase j) =
        pairSum (across a b C) ((s.erase a).erase j) := by
      refine pairSum_congr _ fun i hi k _ => ?_
      simp [across, (mem_erase.mp (mem_erase.mp hi).2).1]
    rw [he]
    simp [direct, across, hj]

end

variable (p : ℝ) (v x : Point 2) {n : ℕ} (y : Config 2 n)

def spectator (i : Fin n) : ℝ :=
  1 + ∑ j ∈ univ.filter (i < ·), ‖y i - y j‖ ^ (-p)

def tailWeight : ℝ := ∏ i, spectator p y i

theorem spectator_one_le (i : Fin n) : 1 ≤ spectator p y i :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem spectator_edge (i j : Fin n) (hij : i < j) :
    ‖y i - y j‖ ^ (-p) ≤ spectator p y i := by
  unfold spectator
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact single_le_sum (f := fun k => ‖y i - y k‖ ^ (-p)) (fun _ _ => by positivity)
    (mem_filter.mpr ⟨mem_univ _, hij⟩)

theorem spectator_le (i : Fin n) : spectator p y i ≤ twoVertex p v x y i := by
  unfold spectator twoVertex
  exact add_le_add_left ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))) _

def loose : Fin (n+2) → ℝ := Fin.cons 1 (Fin.cons 1 (twoVertex p v x y))
def tight : Fin (n+2) → ℝ := Fin.cons (1 + ‖v + v‖ ^ (-p)) (Fin.cons 1 (spectator p y))

theorem loose_one_le (i : Fin (n+2)) : 1 ≤ loose p v x y i := by
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => simpa [loose] using twoVertex_one_le p v x y i

theorem tight_one_le (i : Fin (n+2)) : 1 ≤ tight p v y i := by
  cases i using Fin.cases with
  | zero => exact le_add_of_nonneg_right (by positivity : 0 ≤ ‖v + v‖ ^ (-p))
  | succ i =>
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => simpa [tight] using spectator_one_le p y i

theorem loose_edge (i j : Fin (n+2)) (hij : i < j)
    (hne : ¬(i = 0 ∧ j = (0 : Fin (n+1)).succ)) :
    ‖Insertion.pairConfig v (x,y) i - Insertion.pairConfig v (x,y) j‖ ^ (-p) ≤
      loose p v x y i * loose p v x y j := by
  cases j using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ hij).elim
  | succ j =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hne ⟨rfl,rfl⟩).elim
      | succ j =>
        simp only [Insertion.pairConfig, loose, Fin.cons_zero, Fin.cons_succ, one_mul]
        rw [norm_sub_rev]
        exact twoVertex_add_le p v x y j
    | succ i =>
      simpa only [loose, charge, Fin.cons_succ] using Slice.edge p v x y i.succ j.succ hij

theorem tight_edge (i j : Fin (n+2)) (hij : i < j)
    (he : (i = 0 ∧ j = (0 : Fin (n+1)).succ) ∨ (i ≠ 0 ∧ i ≠ (0 : Fin (n+1)).succ)) :
    ‖Insertion.pairConfig v (x,y) i - Insertion.pairConfig v (x,y) j‖ ^ (-p) ≤
      tight p v y i * tight p v y j := by
  rcases he with ⟨rfl,rfl⟩|⟨hi,hi'⟩
  · simpa only [tight, charge, Fin.cons_zero, Fin.cons_succ] using
      Slice.edge p v x y _ _ hij
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    cases i using Fin.cases with
    | zero => exact (hi' rfl).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ (Fin.succ_lt_succ_iff.mp hij)).elim
        | succ j =>
          simp only [Insertion.pairConfig, tight, Fin.cons_succ]
          exact (spectator_edge p y i j
            (Fin.succ_lt_succ_iff.mp (Fin.succ_lt_succ_iff.mp hij))).trans
              (le_mul_of_one_le_right (zero_le_one.trans (spectator_one_le p y i))
                (spectator_one_le p y j))

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
