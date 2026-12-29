module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Terminal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A vanishing unit mirror forces the signal to vanish on that
sequence. A fixed positive time shift preserves this conclusion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Peak.Wall (Table Template terminal)
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (error)
open MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α κ ξ t₀ K : ℝ}
    {V : ℝ → Raw} {T : Template (signal V)} {t : ℕ → ℝ}

theorem later (ht : Tendsto t atTop atTop) (u : ℝ) :
    Tendsto (fun i => t i + u) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [ht.eventually_ge_atTop (b-u)] with i hi
  exact sub_le_iff_le_add.mp hi

theorem terminal_zero (hν : IsFreeBoundaryState betaChi ν) (h : Table V T α κ ξ t₀ K)
    (ht : Tendsto t atTop atTop)
    (hz : Tendsto (fun i => Shell.mirror ν (T.X (t i)) (terminal (t i))) atTop (𝓝 0)) :
    Tendsto (fun i => signal V (t i)) atTop (𝓝 0) := by
  have hK := (signal_nonneg V t₀).trans (h.cap t₀ le_rfl)
  refine tendsto_order.mpr ⟨fun _ hy => .of_forall fun _ => hy.trans_le (signal_nonneg ..),?_⟩
  intro ε hε
  obtain ⟨C,_,hu⟩ := h.terminal_control hν Current.bounded_twist
    (show 0 < ε / 2 / (K+1) by positivity)
  have hb := hz.const_mul C
  rw [mul_zero] at hb
  filter_upwards [ht.eventually (hu _ (half_pos h.power) (half_lt_self h.power)),
    ht.eventually_ge_atTop 0,hb.eventually_lt_const (half_pos hε)] with i hi ht₀ hm
  have hh := hi 1 (K+1) one_pos le_rfl
    ((Speed.exponential_le zero_le_one (fun _ _ => signal_nonneg ..) h.cap _).trans
      (by linarith only [hK]))
    ((Speed.error_le_one ht₀ _).trans (le_add_of_nonneg_left hK))
  rw [div_mul_cancel₀ _ (by positivity)] at hh
  linarith only [hh,hm]

theorem forward (h : Table V T α κ ξ t₀ K) (ht : Tendsto t atTop atTop)
    (hz : Tendsto (fun i => signal V (t i)) atTop (𝓝 0)) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun i => signal V (t i + u)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := Quiet.block h u
  have he : Tendsto (fun i => error (ξ/2) (t i+u)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (half_pos h.power)).comp
      (later ht u))
  have hb := (hz.add he).const_mul C
  rw [add_zero,mul_zero] at hb
  refine squeeze_zero' (.of_forall fun _ => signal_nonneg ..) ?_ hb
  filter_upwards [(later ht u).eventually hc] with i hi
  exact hi (t i) (le_add_of_nonneg_right hu) (add_sub_cancel_left ..).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
