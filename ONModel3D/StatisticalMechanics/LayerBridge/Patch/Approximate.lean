module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Transfer
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing from continuous tests to the bounded log density ratio,
os/vector/bridge.md, lines 95 and 107–118. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (ρ : Measure X) [IsProbabilityMeasure ρ]

private theorem exists_continuous_bounded_approx {H : X → ℝ} (hm : Measurable H)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ᵐ x ∂ρ, |H x| ≤ R) :
    ∃ G : ℕ → C(X, ℝ), (∀ n x, |G n x| ≤ R) ∧
      ∀ᵐ x ∂ρ, Tendsto (fun n => G n x) atTop (𝓝 (H x)) := by
  have hi : MemLp H 1 ρ := MemLp.of_bound hm.aestronglyMeasurable R
    (by simpa only [Real.norm_eq_abs] using hb)
  have hd := ContinuousMap.toLp_denseRange ℝ ρ ℝ (p := 1) (by norm_num)
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hd (hi.toLp H))
  choose F hF using hu
  have hf : TendstoInMeasure ρ (fun n => ⇑(F n)) atTop H := by
    refine (tendstoInMeasure_of_tendsto_Lp ht).congr (fun n => ?_) hi.coeFn_toLp
    rw [← hF n]
    exact ContinuousMap.coeFn_toLp _ _
  obtain ⟨k, _, hk⟩ := hf.exists_seq_tendsto_ae
  refine ⟨fun n => ⟨fun x => max (-R) (min (F (k n) x) R),
    continuous_const.max ((F (k n)).continuous.min continuous_const)⟩, ?_, ?_⟩
  · intro n x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_nonpos.mpr hR |>.trans hR) (min_le_right _ _)⟩
  · filter_upwards [hk, hb] with x hx h
    have hx' := (tendsto_const_nhds (x := -R)).max (hx.min (tendsto_const_nhds (x := R)))
    rw [min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1] at hx'
    exact hx'

theorem entropy_le_of_tests_ae {p q : X → ℝ} {c C E : ℝ}
    (hp : Measurable p) (hq : Measurable q) (hc : 0 < c)
    (hb : ∀ᵐ x ∂ρ, p x ∈ Set.Icc c C) (hb' : ∀ᵐ x ∂ρ, q x ∈ Set.Icc c C)
    (hi : (∫ x, p x ∂ρ) = 1) (h : ∀ H : C(X, ℝ),
      (∫ x, H x * p x ∂ρ) - Real.log (∫ x, Real.exp (H x) * q x ∂ρ) ≤ E) :
    (∫ x, (Real.log (p x) - Real.log (q x)) * p x ∂ρ) ≤ E := by
  let H := fun x => Real.log (p x) - Real.log (q x)
  let R := Real.log C - Real.log c
  have hR : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hb.exists
    exact sub_nonneg.mpr (Real.log_le_log hc (hx.1.trans hx.2))
  have hh : ∀ᵐ x ∂ρ, |H x| ≤ R := by
    filter_upwards [hb, hb'] with x hx hy
    exact abs_sub_le_iff.mpr
      ⟨sub_le_sub (Real.log_le_log (hc.trans_le hx.1) hx.2) (Real.log_le_log hc hy.1),
       sub_le_sub (Real.log_le_log (hc.trans_le hy.1) hy.2) (Real.log_le_log hc hx.1)⟩
  obtain ⟨G, hG, ht⟩ := exists_continuous_bounded_approx ρ (hp.log.sub hq.log) hR hh
  have h₁ : Tendsto (fun n => ∫ x, G n x * p x ∂ρ) atTop (𝓝 (∫ x, H x * p x ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => R * C)
      (fun n => ((G n).continuous.measurable.mul hp).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hb] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc.trans_le hx.1)]
      exact mul_le_mul (hG n x) hx.2 (hc.le.trans hx.1) hR
    · exact ht.mono fun x hx => hx.mul_const (p x)
  have h₂ : Tendsto (fun n => ∫ x, Real.exp (G n x) * q x ∂ρ) atTop (𝓝 1) := by
    rw [← hi]
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp R * C)
      (fun n => ((G n).continuous.rexp.measurable.mul hq).aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hb'] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (hc.trans_le hx.1)]
      exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hG n x)).2)
        hx.2 (hc.le.trans hx.1) (Real.exp_pos _).le
    · filter_upwards [ht, hb, hb'] with x hx hpx hqx
      have hlim := hx.rexp.mul_const (q x)
      rw [Pi.sub_apply, Real.exp_sub, Real.exp_log (hc.trans_le hpx.1),
        Real.exp_log (hc.trans_le hqx.1), div_mul_cancel₀ _ (hc.trans_le hqx.1).ne'] at hlim
      exact hlim
  have hs := h₁.sub (h₂.log one_ne_zero)
  rw [Real.log_one, sub_zero] at hs
  exact le_of_tendsto hs (Eventually.of_forall fun n => h (G n))

theorem entropy_le_of_tests {p q : X → ℝ} {c C E : ℝ}
    (hp : Measurable p) (hq : Measurable q) (hc : 0 < c)
    (hb : ∀ x, p x ∈ Set.Icc c C) (hb' : ∀ x, q x ∈ Set.Icc c C)
    (hi : (∫ x, p x ∂ρ) = 1) (h : ∀ H : C(X, ℝ),
      (∫ x, H x * p x ∂ρ) - Real.log (∫ x, Real.exp (H x) * q x ∂ρ) ≤ E) :
    (∫ x, (Real.log (p x) - Real.log (q x)) * p x ∂ρ) ≤ E :=
  entropy_le_of_tests_ae ρ hp hq hc (ae_of_all _ hb) (ae_of_all _ hb') hi h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
