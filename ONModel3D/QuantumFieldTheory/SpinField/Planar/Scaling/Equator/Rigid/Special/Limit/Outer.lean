module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A fixed backward shift of the observable leaves its support inside
the original prediction wall. The new mirror lies sixteen times
farther out, with no rounding of the shifted physical time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Peak.Wall (Table Template terminal initial tendsto_terminal physical_window)
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal)
open Speed (error)
open MeasureTheory
open scoped Topology

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {α κ ξ t₀ K : ℝ}
    {V : ℝ → Raw} {T : Template (signal V)}

theorem outer_zero (hμ : IsFreeBoundaryState betaChi μ) (h : Table V T α κ ξ t₀ K)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hz : Tendsto (fun i => signal V (t i)) atTop (𝓝 0)) {u : ℝ} (hu : u ≤ 0) :
    Tendsto (fun i => Shell.mirror μ (T.X (t i+u)) (16*terminal (t i))) atTop (𝓝 0) := by
  have hs : Tendsto (fun i => t i + u) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [ht.eventually_ge_atTop (a-u)] with i hi
    exact sub_le_iff_le_add.mp hi
  have he : Tendsto (fun i => error (ξ/2) (t i+u)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (half_pos h.power)).comp hs)
  obtain ⟨C,hC,hw⟩ := WallGate.heatedPinning Current.bounded_twist
  have hb := ((hz.add he).const_mul (Real.exp u ^ 4)).const_mul C
  rw [add_zero,mul_zero,mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ => Shell.mirror_nonneg ..) ?_
  have hp := physical_window h.alpha h.kappa (half_pos h.power) (half_lt_self h.power)
    h.unit h.room h.compare h.bounded |u|
  filter_upwards [hs.eventually hp,hs.eventually T.bounded,hs.eventually (T.localize 1 one_pos),
    (tendsto_terminal.comp ht).eventually_gt_atTop 0] with i hi hb hl hn
  change 0 < terminal (t i) at hn
  have hh : initial 1 (t i+u) ≤ terminal (t i) := by
    rw [initial,one_mul,Nat.floor_natCast]
    exact Nat.floor_mono (Real.exp_le_exp.mpr (add_le_of_nonpos_right hu))
  have hx := hl.mono (Finset.coe_subset.mpr (Cut.box_subset hh))
  refine (Shell.mirror_le_prediction_bounded hμ hn hC
    (hw betaChi Threshold.betaChi_pos.le le_rfl _ hn).1 hb hx (by omega)).trans ?_
  obtain ⟨j,hj⟩ := h.component (t i+u)
  rw [hj]
  have hf := hi (t i) (by rw [sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg]) j
  rw [add_sub_cancel_left] at hf
  exact mul_le_mul_of_nonneg_left hf hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
