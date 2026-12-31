module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Average the reference trace over the exact logarithmic
window of the magnetic unit. The outer cutoff can grow to the
end of the interval on which the primitive is available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Equator.Quiet.Profile (Primitive bump bump_smooth bump_compact bump_nonneg bump_support
  bump_integral width width_mono)

theorem bump_int : Integrable bump :=
  bump_smooth.continuous.integrable_of_hasCompactSupport bump_compact

theorem integrable_sample (h : ℕ → ℝ) (t s : ℝ) :
    Integrable (fun v => bump v * h (width (t+s-v))) := by
  obtain ⟨C, hc⟩ := ((Set.finite_Iic (width (t+s+1))).image (fun w => |h w|)).bddAbove
  have hm : Measurable (fun v => h (width (t+s-v))) :=
    (measurable_from_nat (f := h)).comp
      (Nat.measurable_ceil.comp (measurable_exp.comp (measurable_const.sub measurable_id)))
  refine (bump_int.mul_const C).mono'
    (bump_smooth.continuous.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards with v
  rcases le_or_gt |v| 1 with hv|hv
  · have hu : width (t+s-v) ≤ width (t+s+1) :=
      width_mono (by linarith only [(abs_le.mp hv).1])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump_nonneg v)]
    exact mul_le_mul_of_nonneg_left (hc ⟨_, hu, rfl⟩) (bump_nonneg v)
  simp [bump_support hv]

theorem integrable_trace (F : Frame) (L u s : ℝ) :
    Integrable (fun v => bump v * F.traceSum L u (F.tracePoint s v)) :=
  integrable_sample (fun w => F.traceSum L u (site w)) F.t s

theorem average_tail {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (s : ℝ) :
    ∃ R₀ T C : ℝ, 0 < R₀ ∧ 0 < C ∧ ∀ {F : Frame} {R L u P c M r a : ℝ},
      F.ν = ν → T ≤ F.t → R₀ ≤ R → R ≤ L → L ≤ exp (c*M) → 0 ≤ P → 0 < a →
      r ∈ Icc (0:ℝ) (1/2) → Primitive F.ν F.V (exp F.t) M c P r a F.A →
      |F.traceAverage L u s - F.traceAverage R u s| ≤ C * P * a * R^(-(1/4:ℝ)) := by
  obtain ⟨k, N, q, C, hk, hN, hq, hC, h⟩ := remote hν
  refine ⟨minimum k s, threshold N s, allowance C s, minimum_pos .., allowance_pos hC s, ?_⟩
  intro F R L u P c M r a hF ht hR hL hu hP ha hr hf
  let B := allowance C s * P * a * R^(-(1/4:ℝ))
  rw [Frame.traceAverage, Frame.traceAverage, ← sub_div, ← integral_sub
    (integrable_trace F L u s) (integrable_trace F R u s), abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2), ← Real.norm_eq_abs]
  refine (div_le_self (norm_nonneg _) one_le_two).trans ?_
  refine (norm_integral_le_of_norm_le (bump_int.mul_const B) ?_).trans_eq
    (by rw [integral_mul_const, bump_integral, one_mul])
  filter_upwards with v
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump_nonneg v)]
  rcases le_or_gt |v| 1 with hv|hv
  · exact mul_le_mul_of_nonneg_left (sum_tail hC hk hN hq (by rwa [hF]) ht hR hL hu
      hr hP ha hf hv u) (bump_nonneg v)
  simp [bump_support hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
