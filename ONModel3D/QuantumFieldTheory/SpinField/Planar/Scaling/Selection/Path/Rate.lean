module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Clock
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Weight
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison with one loss of weight for controls of integrable speed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter MeasureTheory Set

variable {q : ℝ → ℝ} {a : ℝ}

/-- Increasing the rate by a positive constant increases the integral of
a nonnegative error. The time change only requires absolute continuity. -/
theorem Clock.integral_le (h : Clock q a) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hmem : ∀ t, ψ t ∈ Icc (0 : ℝ) 1) (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ψ (Clock.time q a t) = t)
    {H : ℝ → ℝ} (hc : ContinuousOn H (Icc 0 1)) (hn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ H t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a * (∫ u in (0 : ℝ)..t, q u * H u) ≤ ∫ u in (0 : ℝ)..Clock.time q a t, H (ψ u) := by
  let F (z : ℝ) := ∫ u in (0 : ℝ)..z, H (ψ u)
  have hc' : Continuous (fun u => H (ψ u)) := hc.comp_continuous hψ hmem
  have hd (z : ℝ) : HasDerivAt F (H (ψ z)) z :=
    intervalIntegral.integral_hasDerivAt_right (hc'.intervalIntegrable _ _)
      hc'.aestronglyMeasurable.stronglyMeasurableAtFilter hc'.continuousAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc'.continuousOn (s := Icc (0 : ℝ) 1))
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.mpr zero_le_one))
  have hl : LipschitzOnWith ⟨K, hK₀⟩ F (Icc 0 1) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
      (fun z _ => (hd z).differentiableAt) ?_
    intro z hz
    rw [(hd z).deriv]
    exact hK z hz
  have ht' : uIcc 0 t ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hac : AbsolutelyContinuousOnInterval (F ∘ Clock.time q a) 0 t := by
    apply hl.comp_absolutelyContinuousOnInterval (h.maps.mono_left ht')
    exact h.ac.mono (by rw [uIcc_of_le zero_le_one]; exact ht')
  have hi : IntervalIntegrable (fun u => a * (q u * H u)) volume 0 t := by
    have hi' := h.integrable.mono_set (c := 0) (d := t)
      (by rw [uIcc_of_le zero_le_one]; exact ht')
    exact (hi'.mul_continuousOn (hc.mono ht')).const_mul a
  have hf : ∀ᵐ u ∂volume.restrict (Icc 0 t),
      a * (q u * H u) ≤ deriv (F ∘ Clock.time q a) u := by
    filter_upwards [ae_restrict_of_ae h.derivative, ae_restrict_mem measurableSet_Icc] with u hd' hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans ht.2⟩
    rw [((hd _).comp u (hd' hu')).deriv, hinv u hu']
    linarith only [mul_nonneg (hn u hu') h.slack_pos.le]
  have hb := intervalIntegral.integral_mono_ae_restrict ht.1 hi hac.intervalIntegrable_deriv hf
  rw [hac.integral_deriv_eq_sub, Function.comp_apply, Function.comp_apply, Clock.start,
    show F 0 = 0 by simp [F], sub_zero, intervalIntegral.integral_const_mul] at hb
  exact hb

/-- The length of a short path controls the loss between weights, regardless
of the largest speed or the number of changes of direction. -/
theorem table_bound_rate {A B C : ℝ} {H : ℝ → ℝ → ℝ} (hA : 0 ≤ A) (h : Clock q (16 * C))
    (hc : ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (H r) (Icc 0 1))
    (hb : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ H r t ∧ H r t ≤ B)
    (hstep : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r, ∀ t ∈ Icc (0 : ℝ) 1,
      H r t ≤ A + C / (r - s) * (∫ u in (0 : ℝ)..t, q u * H s u)) :
    ∀ t ∈ Icc (0 : ℝ) 1, H 1 t ≤ 8 * A := by
  obtain ⟨ψ, hψ, hmem, hr, hl⟩ := h.inverse
  let G (r t : ℝ) := H r (ψ t)
  have he : ∀ t ∈ Icc (0 : ℝ) 1, G 1 t ≤ 8 * A := by
    refine Drift.table_bound (H := G) (B := B) hA (show 0 ≤ (1 : ℝ) / 16 by norm_num)
      le_rfl (fun r hr' => ((hc r hr').comp_continuous hψ hmem).continuousOn)
      (fun r hr' t _ => hb r hr' _ (hmem t)) ?_
    intro r hr' s hs t ht
    have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hr'.2⟩
    have hint := h.integral_le hψ hmem hl (hc s hs') (fun u hu => (hb s hs' u hu).1) (hmem t)
    rw [hr t ht] at hint
    refine (hstep r hr' s hs _ (hmem t)).trans (add_le_add_right ?_ _)
    have hpos : 0 < r - s := sub_pos.mpr hs.2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hint
      (show 0 ≤ (1 : ℝ) / 16 / (r - s) by positivity))
    exact le_of_eq (by ring)
  intro t ht
  simpa only [G, hl t ht] using he _ (h.maps ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
