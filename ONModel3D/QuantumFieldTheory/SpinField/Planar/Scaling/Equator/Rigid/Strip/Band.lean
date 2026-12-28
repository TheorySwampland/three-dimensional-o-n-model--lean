module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Spectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Compact frequency windows give bounded continuous posteriors.
Only positive energy and the damped mass enter the local domination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set
open scoped Topology

structure Band (P : ℝ → ℝ) : Prop where
  continuous : Continuous P
  bound : ∃ M : ℝ, 0 < M ∧ ∀ s, |P s| ≤ M

variable {σ : Measure ℝ} {w ψ : ℝ → ℝ}

private theorem compact_bound (h : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y, |ψ y| ≤ M := by
  obtain ⟨M, hM, hm⟩ := (IsCompact.image hk h).isBounded.exists_pos_norm_lt
  refine ⟨M, hM, fun y => ?_⟩
  by_cases hy : ψ y = 0
  · simpa [hy] using hM.le
  exact (Real.norm_eq_abs _).symm.trans_le
    (hm (ψ y) (mem_image_of_mem ψ (subset_tsupport ψ hy))).le

private theorem compact_numerator (hs : Spectrum σ w) (h : Continuous ψ)
    (hk : HasCompactSupport ψ) :
    Continuous (fun s => ∫ x, w (s + Real.log x) * ψ (s + Real.log x) ∂σ) := by
  let f := fun t => w t * ψ t
  have hc : Continuous f := hs.smooth.continuous.mul h
  have hf : HasCompactSupport f := HasCompactSupport.mul_left hk
  obtain ⟨M, hm, hM⟩ := compact_bound hc hf
  obtain ⟨R, _, hr⟩ := (show IsCompact (tsupport f) from hf).isBounded.exists_pos_norm_lt
  apply continuous_iff_continuousAt.mpr
  intro s
  let L := Real.exp (R - (s - 1))
  apply continuousAt_of_dominated (F := fun t x => f (t + Real.log x)) _ _
    ((hs.damp 1 one_pos).const_mul (M * Real.exp L))
  · exact ae_of_all _ fun x => (hc.comp (continuous_id.add continuous_const)).continuousAt
  · exact Eventually.of_forall fun t =>
      (hc.measurable.comp (measurable_const.add Real.measurable_log)).aestronglyMeasurable
  filter_upwards [lt_mem_nhds (show s - 1 < s by linarith)] with t ht
  filter_upwards [hs.energy] with x hx
  rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_add]
  by_cases hz : f (t + Real.log x) = 0
  · rw [hz, abs_zero]
    positivity
  have hy := hr _ (subset_tsupport f hz)
  rw [Real.norm_eq_abs] at hy
  have hl : x ≤ L := by
    rw [← Real.exp_log hx]
    exact Real.exp_le_exp.mpr (by linarith only [ht, (le_abs_self _).trans_lt hy])
  exact (hM _).trans (le_mul_of_one_le_right hm.le
    (Real.one_le_exp_iff.mpr (by linarith only [hl])))

theorem posterior_band (hs : Spectrum σ w) (h : Continuous ψ) (hk : HasCompactSupport ψ) :
    Band (posterior σ w ψ) := by
  refine ⟨(compact_numerator hs h hk).div hs.continuous fun s => (hs.square_pos s).ne', ?_⟩
  obtain ⟨M, hm, hM⟩ := compact_bound h hk
  refine ⟨M, hm, fun s => ?_⟩
  rw [posterior, abs_div, abs_of_pos (hs.square_pos s), div_le_iff₀ (hs.square_pos s),
    square, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hs.finite s).const_mul M) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hs.positive _), Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (hs.positive _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
