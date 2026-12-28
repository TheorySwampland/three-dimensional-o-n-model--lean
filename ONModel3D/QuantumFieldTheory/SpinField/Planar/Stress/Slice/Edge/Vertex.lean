module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Local

/-!
# Charging the two prescribed endpoints

The mutual contraction of the two prescribed legs costs a number depending
only on their displacement. Each other contraction is charged to one
spectator, using the earlier spectator when both endpoints are free.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

namespace Slice

variable (p : ℝ) (v x : Point 2) {n : ℕ} (y : Config 2 n)

def charge : Fin (n+2) → ℝ :=
  Fin.cons (1 + ‖v + v‖ ^ (-p)) (Fin.cons 1 (twoVertex p v x y))

theorem one_le_charge (i : Fin (n+2)) : 1 ≤ charge p v x y i := by
  cases i using Fin.cases with
  | zero => exact le_add_of_nonneg_right (by positivity : 0 ≤ ‖v + v‖ ^ (-p))
  | succ i =>
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => simpa [charge] using twoVertex_one_le p v x y i

theorem prod_charge :
    ∏ i, charge p v x y i =
      (1 + ‖v + v‖ ^ (-p)) * ∏ i, twoVertex p v x y i := by
  simp only [charge, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]

theorem edge (i j : Fin (n+2)) (hij : i < j) :
    ‖Insertion.pairConfig v (x, y) i - Insertion.pairConfig v (x, y) j‖ ^ (-p) ≤
      charge p v x y i * charge p v x y j := by
  cases j using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ hij).elim
  | succ j =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simp only [Insertion.pairConfig, charge, Fin.cons_zero, Fin.cons_succ, mul_one]
        rw [show x + v - (x - v) = v + v by abel]
        exact le_add_of_nonneg_left zero_le_one
      | succ j =>
        refine le_trans ?_ (le_mul_of_one_le_left
          (zero_le_one.trans (one_le_charge p v x y j.succ.succ)) (one_le_charge p v x y 0))
        simp only [Insertion.pairConfig, charge, Fin.cons_zero, Fin.cons_succ]
        rw [norm_sub_rev]
        exact twoVertex_add_le p v x y j
    | succ i =>
      replace hij := Fin.succ_lt_succ_iff.mp hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          simp only [Insertion.pairConfig, charge, Fin.cons_zero, Fin.cons_succ, one_mul]
          rw [norm_sub_rev]
          exact twoVertex_sub_le p v x y j
        | succ i =>
          simp only [Insertion.pairConfig, charge, Fin.cons_succ]
          exact (twoVertex_pair_le p v x y i j (Fin.succ_lt_succ_iff.mp hij)).trans
            (le_mul_of_one_le_right (twoVertex_nonneg p v x y i) (twoVertex_one_le p v x y j))

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
