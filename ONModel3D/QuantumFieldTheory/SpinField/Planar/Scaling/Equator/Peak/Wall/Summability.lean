module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # A single reflected lattice series

The original mesh step and the rate can be specified independently.
Use the displaced free prediction for the reverse estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error spacing)
open Set MeasureTheory Real
open Peak (weight_pos weight_le_one summable_weighted summable_error_sq)
open Selection.Speed
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β γ ν ν₀ K C : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}


open Shell (mirror mirror_nonneg)

/-- The free-boundary prediction series is replaced by the measured
reflection at the terminal plane. -/
theorem Table.mirror_sum_iff (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hν : 0 < ν) :
    Summable (fun j : ℕ => mirror μ (T.X j) (terminal j) ^ 2) ↔
      Envelope (exponential (signal V) t₀ ν) 1 := by
  constructor
  · intro hs
    have hν' : 0 < min ν 1 := lt_min hν one_pos
    have ht := h.reflected hμ hν' (min_le_right _ _) hs
    have hh : Summable (fun j : ℕ => signal V j ^ 2) := by
      refine ht.of_norm_bounded_eventually ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t₀] with j hj
      have hl := le_exponential hν'.le (fun _ _ => signal_nonneg ..) h.cap j hj
      rw [sub_self,abs_zero,mul_zero,exp_zero,one_mul] at hl
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (signal_nonneg ..) hl _
    exact Rigid.Quiet.sampled_envelope h hν one_pos hh
  intro he
  obtain ⟨C,hC,hshift⟩ := h.shift hμ Current.bounded_twist
  let d := log 16
  have hd : 0 < d := log_pos (by norm_num)
  have hs : Summable (fun j : ℕ => exponential (signal V) t₀ ν j ^ 2) := by
    simpa only [Speed.time,one_mul,zero_add] using he.summable_square 0 one_pos
  let H := C * exp (4*d)
  have hH : 0 < H := by unfold H; positivity
  refine ((((hs.mul_left (exp (ν*d)^2)).add (summable_error_sq (half_pos h.power))).mul_left
    2).mul_left (H^2)).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (hshift d _ (half_pos h.power) (half_lt_self h.power)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (t₀+d)] with j hu hj
  have h₁ : |(j:ℝ)-d-j| = d := by rw [sub_sub_cancel_left,abs_neg,abs_of_pos hd]
  have hp := hu ((j:ℝ)-d) h₁.le j (sub_add_cancel _ _).le
  rw [sub_sub_cancel_left,mul_neg,neg_neg] at hp
  have hl := le_exponential hν.le (fun _ _ => signal_nonneg ..) h.cap j
    (show t₀ ≤ (j:ℝ) - d by linarith only [hj])
  rw [h₁,neg_mul,exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _),mul_comm] at hl
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hv := hp.trans (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) hH.le)
  refine (pow_le_pow_left₀ (mirror_nonneg ..) hv 2).trans ?_
  rw [mul_pow H,← mul_pow (exp (ν*d))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg H)
  exact add_sq_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
