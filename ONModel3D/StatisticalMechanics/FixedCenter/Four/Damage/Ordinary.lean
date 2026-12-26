module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Tangent

/-! Pointwise control of the angular Hamiltonian bounds the ordinary
log partition by the sum of absolute changes of the strengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage

open Finset Four.Stream
open Leaf (Side)
open Five.Angular (Z F)
open Moderate.Exchange (tableGain)

variable {N : ℕ+} {V E : Type} {m : ℕ} {C R s : ℝ} {I : Finset E}

open PhaseDiagram MeasureTheory

variable [Fintype E] [Fintype V] {J K : E → ℝ}

theorem ordinary (u v : E → V) (J K : E → ℝ) :
    F u v K 0 1 - F u v J 0 1 ≤ ∑ e, |K e - J e| := by
  let q := Arrow.edge u v
  let d := ∑ e, |K e - J e|
  have h (x : V → Circle) :
      XY.angleWeight q K 1 x ≤ Real.exp d * XY.angleWeight q J 1 x := by
    rw [XY.angleWeight, XY.angleWeight, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add,
      ← sum_sub_distrib]
    refine sum_le_sum fun e _ => ?_
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))
  have hi (L : E → ℝ) : Integrable (XY.angleWeight q L 1) (XY.product V) :=
    (XY.continuous_angleWeight _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle : XY.partition q K 1 ≤ Real.exp d * XY.partition q J 1 := by
    rw [XY.partition, XY.partition, ← integral_const_mul]
    exact integral_mono (hi K) ((hi J).const_mul _) h
  rw [F, F, Arrow.Z_zero, Arrow.Z_zero, sub_le_iff_le_add]
  refine (Real.log_le_log (XY.partition_pos q K 1) hle).trans_eq ?_
  rw [Real.log_mul (Real.exp_pos _).ne' (XY.partition_pos _ _ _).ne', Real.log_exp]

variable [DecidableEq V]

theorem compare_table (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (t r : E → ℝ) (h : ∀ e, J e * Real.exp (-(r e)) ≤ K e) :
    tableGain u v J t 1 - tableGain u v K t 1 ≤
      ∑ e, (Arrow.mean u v J t e * r e + |K e - J e|) := by
  rw [Arrow.gain_eq u v hJ, Arrow.gain_eq u v hK, sum_add_distrib]
  linarith only [tangent u v hJ hK t r h, ordinary u v J K]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage
end
