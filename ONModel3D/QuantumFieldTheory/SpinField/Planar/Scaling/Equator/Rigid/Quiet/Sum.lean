module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential
import Mathlib.Tactic.Linarith

/-! Sample the actual wall signal once per unit logarithmic interval.
The one-sided bound within the interval controls even a nonmeasurable
trajectory. The original supremum over real times is retained. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Filter Set
open Peak.Wall (Table Template)
open Peak (weight_pos weight_le_one summable_weighted summable_error_sq)
open Selection.Speed
open Selection.Observation.Estimate.Discrete (signal signal_nonneg Raw)
open scoped Topology

variable {V : ℝ → Raw} {T : Template (signal V)} {α κ ξ t₀ K η ℓ : ℝ}
    (h : Table V T α κ ξ t₀ K)

include h

private theorem majorant (hs : Summable (fun j : ℕ => signal V j ^ 2)) :
    ∃ f : ℕ → ℝ, Summable (fun j => f j ^ 2) ∧
      ∀ t ≥ t₀, signal V t ≤ f ⌊t⌋₊ := by
  obtain ⟨C,hC,hb⟩ := block h 1
  obtain ⟨D,hD⟩ := eventually_atTop.mp hb
  obtain ⟨N,hN⟩ := exists_nat_gt (max D 0)
  let f (j : ℕ) := if j < N then K else C * (signal V j + error (ξ/2) j)
  refine ⟨f,?_,?_⟩
  · refine (((hs.add (summable_error_sq (half_pos h.power))).mul_left 2).mul_left
      (C ^ 2)).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with j hj
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),ite_eq_right hj.not_gt,mul_pow]
    exact mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg _)
  intro t ht
  unfold f
  by_cases hn : ⌊t⌋₊ < N
  · rw [ite_eq_left hn]
    exact h.cap t ht
  have hz : 0 ≤ t := by
    by_contra! hneg
    rw [Nat.floor_of_nonpos hneg.le] at hn
    exact hn (Nat.cast_pos.mp ((le_max_right _ _).trans_lt hN))
  have hf := Nat.floor_le hz
  have hl := ((le_max_left _ _).trans_lt hN).le.trans ((Nat.cast_le.mpr (le_of_not_gt hn)).trans hf)
  rw [ite_eq_right hn]
  refine (hD t hl _ hf (by linarith only [Nat.lt_floor_add_one t])).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (error_antitone (half_pos h.power) (Nat.cast_nonneg _) hz hf)) hC.le

theorem sampled_sum (hη : 0 < η) (hs : Summable (fun j : ℕ => signal V j ^ 2)) :
    Summable (fun j : ℕ => exponential (signal V) t₀ η j ^ 2) := by
  obtain ⟨f,hf,hb⟩ := majorant h hs
  obtain ⟨hr,ht⟩ := summable_weighted hη (fun n => sq_nonneg (f n)) hf
  let C := Real.exp (η*(|t₀|+1))
  have hc : 0 < C := Real.exp_pos _
  refine (ht.mul_left (C^2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => ?_
  refine (Real.le_sqrt (exponential_nonneg hη.le (fun _ _ => signal_nonneg ..) h.cap _)
    (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ =>
      mul_nonneg (weight_pos ..).le (sq_nonneg _)))).mp ?_
  apply ciSup_le
  intro s
  let n := ⌊(s:ℝ)⌋₊
  have hd : |(s:ℝ)-n| ≤ |t₀|+1 := by
    unfold n
    rcases le_total 0 (s:ℝ) with h₀|h₀
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le h₀))]
      linarith only [Nat.lt_floor_add_one (s:ℝ),abs_nonneg t₀]
    rw [Nat.floor_of_nonpos h₀,Nat.cast_zero,sub_zero,abs_of_nonpos h₀]
    linarith only [show t₀ ≤ (s:ℝ) from s.property,neg_le_abs t₀]
  have he : Real.exp (-η * |(s:ℝ)-j|) ≤ C * Peak.weight η j n := by
    unfold C
    rw [Peak.weight,← Real.exp_add,Real.exp_le_exp]
    have hw := abs_sub_le (j:ℝ) (s:ℝ) n
    rw [abs_sub_comm (j:ℝ) (s:ℝ)] at hw
    linarith only [mul_le_mul_of_nonneg_left hw hη.le,mul_le_mul_of_nonneg_left hd hη.le]
  apply Real.le_sqrt_of_sq_le
  refine (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (signal_nonneg ..))
    (mul_le_mul he (hb s s.property) (signal_nonneg ..) (mul_nonneg hc.le (weight_pos ..).le))
    2).trans ?_
  rw [mul_pow,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (sq_le (weight_pos ..).le (weight_le_one hη.le j n))
      (sq_nonneg _)).trans ((hr j).le_tsum n (fun _ _ =>
        mul_nonneg (weight_pos ..).le (sq_nonneg _)))) (sq_nonneg _)

theorem sampled_envelope (hη : 0 < η) (hℓ : 0 < ℓ)
    (hs : Summable (fun j : ℕ => signal V j ^ 2)) :
    Envelope (exponential (signal V) t₀ η) ℓ :=
  envelope_exponential hη.le (fun _ _ => signal_nonneg ..) h.cap (sampled_sum h hη hs) hℓ

open Stress.Fixed (prediction prediction_nonneg)
open Peak.Wall (terminal)

/-- One terminal prediction at each integer logarithmic time detects
exactly the square-integrable envelope at any prescribed rate. -/
theorem wall_sum_iff (hη : 0 < η) :
    Summable (fun j : ℕ => prediction (T.X j) (terminal j) ^ 2) ↔
      Envelope (exponential (signal V) t₀ η) 1 := by
  constructor
  · intro hs
    refine sampled_envelope h hη one_pos ?_
    refine (hs.mul_left (T.A^2)).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually T.read] with j hj
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow]
    exact pow_le_pow_left₀ (signal_nonneg ..) hj 2
  intro he
  have hs : Summable (fun j : ℕ => exponential (signal V) t₀ η j ^ 2) := by
    simpa only [time,one_mul,zero_add] using he.summable_square 0 one_pos
  refine hs.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t₀] with j hj
  have hb := le_exponential hη.le (fun _ _ => signal_nonneg V _) h.cap (j:ℝ) hj
  rw [sub_self,abs_zero,mul_zero,Real.exp_zero,one_mul] at hb
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (prediction_nonneg ..) (le_trans ?_ hb) 2
  obtain ⟨i,hi⟩ := h.component j
  rw [hi]
  exact Finset.single_le_sum (f := fun l => prediction
    (Selection.Observation.Estimate.Discrete.vector (spacing j) (V j) l) (terminal j))
      (fun _ _ => prediction_nonneg ..) (Finset.mem_univ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
