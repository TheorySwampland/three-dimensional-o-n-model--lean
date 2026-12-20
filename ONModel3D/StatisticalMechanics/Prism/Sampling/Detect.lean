module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! Detection of a continuous density by tests away from the origin
in prism/sampling.md, lines 84–95. The inverse coordinate on the positive
half-line is y ↦ 2 log y. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Filter Set
open scoped ContDiff Topology

private theorem log_exp_half (t : ℝ) : 2 * Real.log (Real.exp (t/2)) = t := by
  rw [Real.log_exp]
  ring

theorem compact_exp_half {a : ℝ} {g : ℝ → ℂ} (ha : 0 < a) (_hc : Continuous g)
    (hs : HasCompactSupport g) (hg : tsupport g ⊆ Ici a) :
    HasCompactSupport (fun t : ℝ => g (Real.exp (t/2))) := by
  have hc : ContinuousOn (fun y => 2 * Real.log y) (tsupport g) :=
    continuousOn_const.mul (continuousOn_id.log fun y hy => (ha.trans_le (hg hy)).ne')
  refine HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image_of_continuousOn hc) ?_
  intro t ht
  exact ⟨Real.exp (t/2), subset_closure (show Real.exp (t/2) ∈ Function.support g from ht),
    log_exp_half t⟩

theorem zero_of_exp_tests {R : ℝ} (hR : 0 ≤ R) {w : ℝ → ℂ} (hw : Continuous w)
    (h : ∀ a : ℝ, R < a → ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Ici a → (∫ t : ℝ, g (Real.exp (t/2)) * w t) = 0)
    (t : ℝ) (ht : R < Real.exp (t/2)) : w t = 0 := by
  by_contra hn
  let y := Real.exp (t/2)
  obtain ⟨a, ha, hay⟩ := exists_between ht
  let L (x : ℝ) := ((w t)⁻¹ * w (2 * Real.log x)).re
  have hLy : L y = 1 := by
    simp only [L, y, log_exp_half, inv_mul_cancel₀ hn, Complex.one_re]
  have hc : ContinuousAt L y := by
    have ht' := (Real.exp_pos (t/2)).ne'
    exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul
      (hw.continuousAt.comp (continuousAt_const.mul (Real.continuousAt_log ht'))))
  have hu : {x | a < x ∧ 0 < L x} ∈ 𝓝 y :=
    inter_mem (Ioi_mem_nhds hay) (hc.preimage_mem_nhds (Ioi_mem_nhds (hLy.symm ▸ zero_lt_one)))
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let b : ContDiffBump y := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let g (x : ℝ) : ℂ := (b x : ℂ) * (w t)⁻¹
  have hg : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul contDiff_const
  have hgb : Function.support g ⊆ Function.support b := by
    intro x hx hx'
    apply hx
    simp [g, show b x = 0 from hx']
  have hs := b.hasCompactSupport.mono hgb
  have hg' : tsupport g ⊆ Ici a := by
    intro x hx
    have hx' : x ∈ tsupport b := closure_mono hgb hx
    rw [b.tsupport_eq] at hx'
    exact (hsub hx').1.le
  let F (s : ℝ) := g (Real.exp (s/2)) * w s
  have hF : Continuous F :=
    (hg.continuous.comp (Real.continuous_exp.comp (continuous_id.div_const _))).mul hw
  have hsF : HasCompactSupport F :=
    (compact_exp_half (hR.trans_lt ha) hg.continuous hs hg').mul_right (f' := w)
  have hi : Integrable F := hF.integrable_of_hasCompactSupport hsF
  have hval (s : ℝ) : (F s).re = b (Real.exp (s/2)) * L (Real.exp (s/2)) := by
    simp only [F, g, L, log_exp_half, mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hnn : 0 ≤ fun s => (F s).re := by
    intro s
    change 0 ≤ (F s).re
    rw [hval]
    by_cases hb : b (Real.exp (s/2)) = 0
    · rw [hb, zero_mul]
    have hm : Real.exp (s/2) ∈ tsupport b :=
      subset_closure (show Real.exp (s/2) ∈ Function.support b from hb)
    rw [b.tsupport_eq] at hm
    exact mul_nonneg b.nonneg (hsub hm).2.le
  have hne : (F t).re ≠ 0 := by
    rw [hval, show Real.exp (t/2) = y from rfl, hLy, mul_one]
    exact (b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)).ne'
  have hp : 0 < ∫ s, (F s).re :=
    integral_pos_of_integrable_nonneg_ne_zero (Complex.continuous_re.comp hF) hi.re hnn hne
  have he : (∫ s, (F s).re) = 0 := by
    have hz : (∫ s, F s) = 0 := h a ha g hg hs hg'
    exact (Complex.reCLM.integral_comp_comm hi).trans (by rw [hz, map_zero])
  exact hp.ne' he

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
