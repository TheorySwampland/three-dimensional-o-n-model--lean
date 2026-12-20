module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Green
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.SiteVariance
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Contraction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ZeroMagnetization

/-! An explicit upper bound on the onset of bulk magnetization. This is
the temperature estimate of ising-ii/random.md, lines 116–148, and the
strict numerical hypothesis in its equation (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open Filter
open scoped Topology

open MeasureTheory Real

variable {N : ℕ+} {β : ℝ}

theorem beta_le_of_zero (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0) :
    β ≤ 1.517281 / 6 * (N.val : ℝ) := by
  have hi := isotropicState_spec N β
  have he := ergodic_of_pure hi.1 (zeroPhase_all N β hβ hm).2
  have hz := norm_le_zero_iff.mp ((norm_magnetization_le hi.1 hi.2.1).trans_eq hm)
  exact (variance_bound hβ he hz green_single).trans_eq (mul_comm _ _)

theorem positive_of_gt (h : 1.517281 / 6 * (N.val : ℝ) < β) :
    0 < spontaneousMagnetization N β := by
  refine lt_of_le_of_ne (spontaneousMagnetization_mem_Icc N β).1 fun e => ?_
  exact (beta_le_of_zero (lt_of_le_of_lt (by positivity) h) e.symm).not_gt h

theorem criticalBeta_le (N : ℕ+) :
    criticalBeta N ≤ 1.517281 / 6 * (N.val : ℝ) := by
  apply le_of_forall_pos_le_add
  intro ε he
  exact criticalBeta_le_of_pos (by positivity) (positive_of_gt (lt_add_of_pos_right _ he))

theorem criticalBeta_lt (N : ℕ+) :
    criticalBeta N < 0.2529 * (N.val : ℝ) :=
  (criticalBeta_le N).trans_lt (mul_lt_mul_of_pos_right (by norm_num) (Nat.cast_pos.mpr N.pos))

theorem strict_contraction (hN : 2 ≤ N.val) (hb : β ≤ criticalBeta N) :
    5 * β * Real.sqrt (N.val+8 : ℝ) / ((N.val:ℝ)*(N.val+2)) < 1 :=
  contraction (by exact_mod_cast hN) (hb.trans (criticalBeta_lt N).le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
