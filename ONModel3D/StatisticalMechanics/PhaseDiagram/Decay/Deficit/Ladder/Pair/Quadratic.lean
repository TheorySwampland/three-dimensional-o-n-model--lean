module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Grade

/-! The homogeneous drift identity of positive/companion.md (3). The cross term is kept
as an ordinary drift. On either side only the squares of degrees two and three remain after
shifting the noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series

variable {I J : Type} [DecidableEq I] [DecidableEq J]

theorem cut_low_mul (s : Bool) (F : Series (I ⊕ J) ℝ) :
    cut Table.Partition.Pure (low s F * low s F) =
      grade s 1 F * grade s 1 F + grade s 1 F * grade s 2 F + grade s 2 F * grade s 1 F := by
  simp (disch := decide) only [low, add_mul, mul_add, cut_add, cut_product]
  norm_num
  ring

theorem cut_cross {s t : Bool} (hst : s ≠ t) (F : Series (I ⊕ J) ℝ) :
    cut Table.Partition.Pure (low s F * low t F) = 0 := by
  simp (disch := decide) only [low, add_mul, mul_add, cut_add, cut_product, hst, false_and,
    ite_false, add_zero]

/-- The part of the square not removed by the degree-three cut on one side. -/
theorem high_square (s : Bool) (F : Series (I ⊕ J) ℝ) :
    low s F * low s F - cut Table.Partition.Pure (low s F * low s F) =
      2 * (low s F * grade s 3 F) + (grade s 2 F * grade s 2 F - grade s 3 F * grade s 3 F) := by
  rw [cut_low_mul, low]
  ring

/-- The correction of the noise on the side where another insertion is made. -/
def shifted (s : Bool) (F Γ H : Series (I ⊕ J) ℝ) : Series (I ⊕ J) ℝ :=
  H + grade s 3 F * Γ

/-- The drift coming from one side. -/
def sideFlux (s : Bool) (F Γ H : Series (I ⊕ J) ℝ) : Series (I ⊕ J) ℝ :=
  low s F * shifted s F Γ H + const (1/2) *
    ((grade s 2 F * grade s 2 F - grade s 3 F * grade s 3 F) * Γ)

/-- The two one-sided drifts and the cross drift. -/
theorem flux_eq {F : Series (I ⊕ J) ℝ} (h : F ∅ = 0) (Γ H : Series (I ⊕ J) ℝ) :
    flux Table.Partition.Pure F Γ H =
      sideFlux true F Γ H + sideFlux false F Γ H + low true F * (low false F * Γ) := by
  have h1 : cut Table.Partition.Pure F * cut Table.Partition.Pure F -
      cut Table.Partition.Pure (cut Table.Partition.Pure F * cut Table.Partition.Pure F) =
      (low true F * low true F - cut Table.Partition.Pure (low true F * low true F)) +
        (low false F * low false F - cut Table.Partition.Pure (low false F * low false F)) +
          2 * (low true F * low false F) := by
    simp only [cut_eq h, add_mul, mul_add, cut_add, cut_cross (show true ≠ false by decide),
      cut_cross Bool.false_ne_true]
    ring
  rw [flux, h1, high_square, high_square, cut_eq h, sideFlux, sideFlux, shifted, shifted]
  linear_combination
    (Γ * (low true F * grade true 3 F + low false F * grade false 3 F + low true F * low false F)) *
      const_half (J := I ⊕ J)

/-- The one-sided term as three single insertions and two double insertions. -/
theorem sideFlux_eq (s : Bool) (F Γ H : Series (I ⊕ J) ℝ) :
    sideFlux s F Γ H =
      grade s 1 F * shifted s F Γ H + grade s 2 F * shifted s F Γ H +
      grade s 3 F * shifted s F Γ H +
      const (1/2) * (grade s 2 F * grade s 2 F * Γ) -
      const (1/2) * (grade s 3 F * grade s 3 F * Γ) := by
  rw [sideFlux, low]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end
