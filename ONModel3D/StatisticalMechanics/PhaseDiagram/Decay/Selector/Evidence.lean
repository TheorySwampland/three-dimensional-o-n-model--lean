module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Select

/-! The vanishing of the remainder from the three estimates on the circles at every large
radius, the assembly in decay-vanish.md, section five. `C R` is the reflected square of the
magnetic part and `T R` that of the double label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector

open MeasureTheory Set Polynomial Filter
open scoped Topology

/-- The circles with a mark in each of two mirrored windows, with their mean weights at the
two marks. `upper` counts the circles which meet a tube, `lower` is reflection positivity
against the magnetic part, and `inverse` is the mean time in a tube. -/
structure Evidence (C T B κ e : ℝ) (h : ℝ[X]) : Prop where
  exists_law : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (m : Measure Ω) (_ : IsFiniteMeasure m)
    (q q' : Ω → ℝ), Measurable q ∧ Measurable q' ∧ (∀ ω, q ω ∈ Ioc 0 κ⁻¹) ∧ (∀ ω, q' ω ∈ Icc 0 κ⁻¹) ∧
      ∫ ω, q ω ∂m ≤ C + e ∧
      h.eval (Weight.level κ) ^ 2 * C - e ≤ ∫ ω, h.eval (q ω) * h.eval (q' ω) ∂m ∧
      Integrable (fun ω => (q ω)⁻¹) m ∧ ∫ ω, (q ω)⁻¹ ∂m ≤ B ∧ m.real univ ≤ B ∧ T - e ≤ m.real univ

/-- The mass near the chain, for the parameter `δ`. -/
private def near (C B δ : ℝ) : ℝ := (C - (5 * B * δ + δ) - 2 * δ * (1 + δ) * B) / (1 + δ) ^ 2

/-- The error of `mass_le` for the parameter `δ`. -/
private def error (C B δ : ℝ) : ℝ := δ + (C + (5 * B * δ + δ)) / (1 - 4 * δ) +
  √(B * (C + (5 * B * δ + δ) - min ((1 - 4 * δ) * near C B δ) (near C B δ)))

private theorem error_small (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ c ∈ Icc 0 B, error c B δ ≤ c + ε := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun c _ => ?_
  have h1 : ContinuousAt (fun z : ℝ × ℝ => near z.2 B z.1) (0, c) := by
    unfold near
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h2 : ContinuousAt (fun z : ℝ × ℝ => error z.2 B z.1 - z.2) (0, c) := by
    unfold error
    have h3 : ContinuousAt (fun z : ℝ × ℝ => (z.2 + (5 * B * z.1 + z.1)) / (1 - 4 * z.1)) (0, c) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h4 : ContinuousAt (fun z : ℝ × ℝ => (1 - 4 * z.1) * near z.2 B z.1) (0, c) :=
      ContinuousAt.mul (by fun_prop) h1
    have h5 : ContinuousAt (fun z : ℝ × ℝ => z.2 + (5 * B * z.1 + z.1)) (0, c) := by fun_prop
    exact ((continuousAt_fst.add h3).add
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul (h5.sub (h4.min h1))))).sub
        continuousAt_snd
  have h3 : error c B 0 - c = 0 := by simp [error, near]
  have h4 := h2.eventually (gt_mem_nhds (show error (0, c).2 B (0, c).1 - (0, c).2 < ε by
    rw [h3]; exact hε))
  exact h4.mono fun z hz => by linarith

/-- The remainder vanishes. -/
theorem excess_le {C T : ℕ → ℝ} {B : ℝ} (hB : 0 < B) (hC : ∀ R, 0 ≤ C R ∧ C R ≤ B)
    (h : ∀ κ e : ℝ, 0 < κ → κ < 1 → 0 < e → ∀ h : ℝ[X], ∀ᶠ R in atTop,
      Evidence (C R) (T R) B κ e h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, T R ≤ C R + ε := by
  -- one parameter for all errors
  have hlim : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ c ∈ Icc 0 B, error c B δ ≤ c + ε :=
    eventually_nhdsWithin_of_eventually_nhds (error_small B hε)
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := (hlim.and ((eventually_mem_nhdsWithin.mono fun _ h => h).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))))).exists
  have hδ0 : 0 < δ := hδ0
  have hκ : 0 < δ ^ 2 := by positivity
  have hκ1 : δ ^ 2 < 1 := by nlinarith
  have hl := Weight.level_bounds hκ
  rw [Real.sqrt_sq hδ0.le] at hl
  have hmem : Weight.level (δ ^ 2) ∈ Icc 0 (δ ^ 2)⁻¹ :=
    ⟨by linarith, hl.2.trans (one_le_inv₀ hκ |>.mpr hκ1.le)⟩
  obtain ⟨p, hp, hpc⟩ := exists_cap (η := δ) (ε := δ) hδ0 hδ0 hmem
  filter_upwards [h (δ ^ 2) δ hκ hκ1 hδ0 p] with R hR
  obtain ⟨Ω, _, m, _, q, q', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hR.exists_law
  obtain ⟨hC0, hCB⟩ := hC R
  have h11 := mass_le (C := C R) (B := B) (c := Weight.level (δ ^ 2)) (η := δ)
    (e := 5 * B * δ + δ) (M := (δ ^ 2)⁻¹) (ε := δ) (h := p) h1 h2 h3 h4 (by linarith) hδ0.le hpc
    (h5.trans (by nlinarith [mul_pos hB hδ0])) ?_ h7 h8 h9
  · have h12 := hδ (C R) ⟨hC0, hCB⟩
    set X := near (C R) B δ with hX
    have h13 : 0 < Weight.level (δ ^ 2) - δ := by linarith
    have h14 : (C R + (5 * B * δ + δ)) / (Weight.level (δ ^ 2) - δ) ≤
        (C R + (5 * B * δ + δ)) / (1 - 4 * δ) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have h15 : min ((1 - 4 * δ) * X) X ≤ (Weight.level (δ ^ 2) - δ) * X := by
      rcases le_total 0 X with h | h
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (by linarith) h)
      · exact (min_le_right _ _).trans (by nlinarith)
    have h16 : √(B * (C R + (5 * B * δ + δ) - (Weight.level (δ ^ 2) - δ) * X)) ≤
        √(B * (C R + (5 * B * δ + δ) - min ((1 - 4 * δ) * X) X)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hB.le)
    have h17 : m.real univ ≤ (C R + (5 * B * δ + δ)) / (Weight.level (δ ^ 2) - δ) +
        √(B * (C R + (5 * B * δ + δ) - (Weight.level (δ ^ 2) - δ) * X)) := h11
    have h18 : error (C R) B δ = δ + (C R + (5 * B * δ + δ)) / (1 - 4 * δ) +
        √(B * (C R + (5 * B * δ + δ) - min ((1 - 4 * δ) * X) X)) := rfl
    linarith
  · refine le_trans ?_ h6
    have h12 : (1 - δ) ^ 2 ≤ p.eval (Weight.level (δ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hp 2
    have h13 := mul_le_mul_of_nonneg_right h12 hC0
    nlinarith [mul_pos hB hδ0, mul_nonneg hδ0.le hC0, mul_nonneg hδ0.le (sub_nonneg.mpr hCB)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector
end
