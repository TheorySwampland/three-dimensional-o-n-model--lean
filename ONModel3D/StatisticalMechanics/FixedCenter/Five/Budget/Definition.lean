module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Definition

/-! The three terms of the slope budget, written as unconditional sums.
This form is also used for the cost of the cap at the two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget

open Split Moment Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ} {D : ℝ} {d : V → ℝ}

def retained (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (l r : ℝ) :=
  ∑ i, above u v J s d i l r

def discarded (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (r : ℝ) :=
  ∑ i, below u v J s d i r

def tail (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (K : ℕ) :=
  ∑ i, tailAvg u v J s d i K

theorem budget_eq (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (l r k : ℝ) (K : ℕ) :
    Charge.budget u v J s d l r k K =
      k ^ (1-l) * retained u v J s d l r + discarded u v J s d r +
      r ^ (-l) * (tail u v J s d K + Real.exp (-(K:ℝ)) * Fintype.card V) := by
  rw [Charge.budget, sum_filter, sum_filter, show -1-l = -l-1 by ring, sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card V : ℝ)]
  rfl

variable (h : Network u v J D) (s : E → ℝ) (hd : Box d)
include h hd

theorem retained_nonneg (l r : ℝ) : 0 ≤ retained u v J s d l r := by
  refine sum_nonneg fun i _ => ?_
  rw [above]
  split
  · exact mul_nonneg (Real.rpow_nonneg (hd.pos i).le _) (shift_nonneg u v h.strength s hd i)
  · exact le_rfl

theorem discarded_nonneg (r : ℝ) : 0 ≤ discarded u v J s d r := by
  refine sum_nonneg fun i _ => nonneg_of_mul_nonneg_right ?_ (mass_pos h.strength u v s d)
  rw [mass_below h s hd]
  exact belowMass_nonneg h s hd i r

theorem tail_nonneg (K : ℕ) : 0 ≤ tail u v J s d K :=
  sum_nonneg fun i _ => tailAvg_nonneg h s hd i K

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget
end
