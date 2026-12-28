module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Frame

/-!
# Normalized block averages with optional discarded cells
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Block

open Matrix MeasureTheory
open Gaussian (Table Frame)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- A partition with some cells omitted. Empty cells may be omitted
to keep the number of rows constant as the lattice scale varies. -/
structure Partition (I J : Type) where
  tag : I → J
  keep : J → Bool

namespace Partition

variable (P : Partition I J)

def cell (j : J) : Finset I := Finset.univ.filter fun i => P.tag i = j

omit [Fintype J] in
theorem mem_cell {i : I} {j : J} : i ∈ P.cell j ↔ P.tag i = j := by
  simp [cell]

def weight (j : J) : ℝ :=
  if P.keep j then (Real.sqrt (P.cell j).card)⁻¹ else 0

omit [Fintype J] in
theorem weight_sq (j : J) :
    P.weight j ^ 2 = if P.keep j then ((P.cell j).card : ℝ)⁻¹ else 0 := by
  unfold weight
  split
  · rw [inv_pow, Real.sq_sqrt (by positivity)]
  · norm_num

def matrix : Matrix I J ℝ := Matrix.of fun i j => if P.tag i = j then P.weight j else 0

theorem entry (i k : I) :
    (P.matrix * P.matrixᵀ) i k =
      if P.tag k = P.tag i then P.weight (P.tag i)^2 else 0 := by
  simp [Matrix.mul_apply,matrix,ite_mul,mul_ite,sq]
  by_cases h : P.tag i = P.tag k
  · rw [h]
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

omit [Fintype J] in
theorem card_mul (i : I) : ((P.cell (P.tag i)).card:ℝ) * P.weight (P.tag i)^2 =
    if P.keep (P.tag i) then 1 else 0 := by
  have hc : 0 < (P.cell (P.tag i)).card :=
    Finset.card_pos.mpr ⟨i,(P.mem_cell).mpr rfl⟩
  rw [P.weight_sq]
  split
  · exact mul_inv_cancel₀ (by positivity)
  · exact mul_zero _

theorem project (x : Table I) (i : I) :
    ((P.matrix * P.matrixᵀ) *ᵥ x) i =
      P.weight (P.tag i)^2 * ∑ k ∈ P.cell (P.tag i), x k := by
  simp only [mulVec,dotProduct,P.entry,ite_mul,zero_mul,← Finset.sum_filter,
    Finset.mul_sum,cell]

theorem square : (P.matrix * P.matrixᵀ) * (P.matrix * P.matrixᵀ) =
    P.matrix * P.matrixᵀ := by
  ext i k
  let v : Table I := fun j => (P.matrix * P.matrixᵀ) j k
  change ((P.matrix * P.matrixᵀ) *ᵥ v) i = v i
  have he : (∑ j ∈ P.cell (P.tag i), v j) =
      ((P.cell (P.tag i)).card:ℝ) * v i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold v
    rw [P.entry,P.entry,P.mem_cell.mp hj]
  rw [P.project,he,← mul_assoc,mul_comm _ ((P.cell (P.tag i)).card:ℝ),P.card_mul]
  split
  · exact one_mul _
  · rename_i h
    unfold v
    rw [P.entry,P.weight_sq,ite_eq_right h]
    simp

def frame : Frame I J where
  map := P.matrix
  square := P.square

end Partition

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Block
end
