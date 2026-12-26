module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Logarithm

/-! The degree-three and same-side cut of the quadratic and cubic terms. Only
products of the six low coefficients remain. See positive/companion.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)

open scoped Classical

variable {I J : Type} [DecidableEq I] [DecidableEq J] {D : Series (I ⊕ J) ℝ}

/-- A pair of low factors on the same side retains one homogeneous degree. -/
theorem grade_mul (s : Bool) (r l : ℕ) (D : Series (I ⊕ J) ℝ) :
    grade s (r+l) (grade s r D * grade s l D) = grade s r D * grade s l D := by
  ext B
  by_cases h : On s B ∧ #B = r+l
  · exact ite_eq_left h
  refine (ite_eq_right h).trans (Eq.symm ?_)
  rw [Series.mul_apply]
  refine sum_eq_zero fun S hS => ?_
  have hS' := mem_powerset.mp hS
  by_cases h₁ : On s S ∧ #S = r
  · have h₂ : ¬(On s (B \ S) ∧ #(B \ S) = l) := by
      intro h₂
      apply h
      constructor
      · intro x hx
        by_cases hy : x ∈ S
        · exact h₁.1 x hy
        · exact h₂.1 x (mem_sdiff.mpr ⟨hx,hy⟩)
      · rw [← h₁.2,← h₂.2,card_sdiff_of_subset hS']
        have := card_le_card hS'
        omega
    simp [grade,cut,h₂]
  · simp [grade,cut,h₁]

theorem cut_triple (s t : Bool) {r l d : ℕ} (hr : 0 < r) (hd : 0 < d)
    (D : Series (I ⊕ J) ℝ) :
    cut Table.Partition.Pure (grade s r D * grade s l D * grade t d D) =
      if s = t ∧ r+l+d ≤ 3 then grade s r D * grade s l D * grade t d D else 0 := by
  have h := cut_product s t (Nat.add_pos_left hr l) hd (grade s r D * grade s l D) D
  rwa [grade_mul] at h

def squareSide (s : Bool) (D : Series (I ⊕ J) ℝ) :=
  grade s 1 D * grade s 1 D + grade s 1 D * grade s 2 D + grade s 2 D * grade s 1 D

theorem cut_square (h : D ∅ = 0) :
    cut Table.Partition.Pure (D^2) = squareSide true D + squareSide false D := by
  rw [sq,cut_inside,cut_eq h,add_mul,mul_add,mul_add,cut_add,cut_add,cut_add,
    cut_cross (by decide : true ≠ false),cut_cross (by decide : false ≠ true),add_zero,zero_add,
    cut_low_mul,cut_low_mul]
  rfl

theorem cut_cube (h : D ∅ = 0) :
    cut Table.Partition.Pure (D^3) =
      grade true 1 D * grade true 1 D * grade true 1 D +
        grade false 1 D * grade false 1 D * grade false 1 D := by
  rw [pow_succ,cut_inside,cut_square h,cut_eq h]
  simp (disch := decide) only [squareSide,low,add_mul,mul_add,cut_add,cut_triple]
  norm_num

theorem quadratic_form (h : D ∅ = 0) :
    cut Table.Partition.Pure (cut Table.Partition.Pure D * cut Table.Partition.Pure D) =
      squareSide true D + squareSide false D := by
  rw [← cut_inside,← sq,cut_square h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
