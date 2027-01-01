module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Block
import Mathlib.Tactic.Linarith

/-! One exact equation for the whole family of backward arm lengths.
The inverse acts for k lattice periods at each delay and leaves the
outer column on the left. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
local notation "W" => X →L[ℝ] X
local notation "C" => Flow.Column X K
local notation "Y" => Flow.Seq (Flow.Column X K)

theorem carry_cancel {A : W} (h : IsUnit (1+A)) (k : ℕ) :
    Flow.carry k A * (1+A)^k = 1 := by
  unfold Flow.carry
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mul]
  | succ k ih =>
    rw [pow_succ,pow_succ' (1+A),mul_assoc,← mul_assoc _ (1+A),
      Ring.inverse_mul_cancel _ h,one_mul,ih]

variable [CompleteSpace X]

theorem power_equation {A : W} {k : ℕ} (hA : IsUnit (1+A))
    (hh : |(1/2:ℝ)| * ‖Flow.carry k A‖ < 1) (U : C) :
    equation k A (Flow.spread U (period_power k A)) = inject U := by
  have hr (n : ℕ) : (period_power k A n).comp ((1+A)^k) =
      (1/2:ℝ)^n • Flow.carry k A ^ n := by
    change (Flow.powers (1/2) (Flow.carry k A) n) * (1+A)^k = _
    rw [Flow.powers_apply hh,smul_mul_assoc,pow_succ,mul_assoc,carry_cancel hA,mul_one]
  refine Flow.Seq.ext fun n => ?_
  change (U.comp (period_power k A n)).comp ((1+A)^k) -
    delayed (Flow.spread U (period_power k A)) n = first U n
  rw [ContinuousLinearMap.comp_assoc,hr]
  cases n with
  | zero => rw [pow_zero,pow_zero,one_smul,delayed,first,sub_zero]; rfl
  | succ n =>
    rw [first,delayed,sub_eq_zero,Flow.spread_apply,period_power,Flow.powers_apply hh,
      ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_smul,smul_smul,pow_succ']

theorem near_power (k : ℕ) :
    ∀ᶠ A : W in 𝓝 0, ∀ U : C, equation k A (Flow.spread U (period_power k A)) = inject U := by
  have hu : ∀ᶠ A : W in 𝓝 0, IsUnit (1+A) := by
    have h : Continuous (fun A : W => 1+A) := continuous_const.add continuous_id
    exact (h.tendsto 0).eventually (Units.isOpen.mem_nhds (by rw [add_zero]; exact isUnit_one))
  have hv := (Flow.carry_analytic («W» := X) k).continuousAt.tendsto
  rw [Flow.carry_zero] at hv
  have hh : |(1/2:ℝ)| * ‖(1:W)‖ < 1 := by
    have hn : ‖(1:W)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  filter_upwards [hu,(hv.norm.const_mul _).eventually_lt_const hh] with A ha hb
  exact power_equation ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
