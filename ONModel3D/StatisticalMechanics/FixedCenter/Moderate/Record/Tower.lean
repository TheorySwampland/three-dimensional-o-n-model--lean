module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The tower property of the conditional mean `look` for a fixed set of sites, the
composition of two conditional means and the convexity consequences. A factor `G` which
depends only on the read projections has to be measurable and bounded. See
research/critical-state/work/moderate.md, section 三, item 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {I : Type} [DecidableEq I] [Fintype I] {N : ℕ+} {a b : Fin N} (hab : a ≠ b)
  {H F G : (I → Spin N) → ℝ} {S S' : Finset I}

/-- The Gibbs law of an action. -/
def law (H : (I → Spin N) → ℝ) : Measure (I → Spin N) := (prior I N).tilted H

omit [DecidableEq I] in
theorem mean_eq_integral (H F : (I → Spin N) → ℝ) : mean H F = ∫ σ, F σ ∂law H := by
  rw [law, integral_tilted, mean, partition, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [smul_eq_mul]
  ring

omit [DecidableEq I] in
theorem law_probability (hH : Continuous H) : IsProbabilityMeasure (law H) :=
  isProbabilityMeasure_tilted (integrable_continuous hH.rexp)

omit [DecidableEq I] [Fintype I] in
theorem exists_bound [Finite I] (hF : Continuous F) : ∃ M, ∀ σ, |F σ| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨M, fun σ => hM σ (Set.mem_univ σ)⟩

omit [DecidableEq I] in
theorem mean_mono (hH : Continuous H) (hF : Measurable F) (hG : Measurable G) {M M' : ℝ}
    (hM : ∀ σ, |F σ| ≤ M) (hM' : ∀ σ, |G σ| ≤ M') (h : ∀ σ, F σ ≤ G σ) : mean H F ≤ mean H G := by
  have := law_probability (N := N) hH
  rw [mean_eq_integral, mean_eq_integral]
  exact integral_mono (Integrable.of_bound hF.aestronglyMeasurable M (ae_of_all _ hM))
    (Integrable.of_bound hG.aestronglyMeasurable M' (ae_of_all _ hM')) h

omit [DecidableEq I] in
theorem mean_nonneg (h : ∀ σ, 0 ≤ F σ) : 0 ≤ mean H F := by
  rw [mean_eq_integral]
  exact integral_nonneg h

/-- The tower property for a factor which depends only on the projections at `S`. -/
theorem mean_known_look (hH : Continuous H) (hF : Continuous F) (hG : Known a b S G)
    (hm : Measurable G) {M : ℝ} (hM : ∀ σ, |G σ| ≤ M) :
    mean H (fun σ => G σ * look hab H F S σ) = mean H (fun σ => G σ * F σ) := by
  have hl := continuous_look (S := S) hab hH hF
  obtain ⟨M₁, h₁⟩ := exists_bound hF
  obtain ⟨M₂, h₂⟩ := exists_bound hH.rexp
  obtain ⟨M₃, h₃⟩ := exists_bound hl
  have hb {K : (I → Spin N) → ℝ} {M' : ℝ} (hK : ∀ σ, |K σ| ≤ M') (σ : I → Spin N) :
      |G σ * K σ * Real.exp (H σ)| ≤ M * M' * M₂ := by
    rw [abs_mul, abs_mul]
    have h0 : 0 ≤ M := (abs_nonneg _).trans (hM σ)
    have h0' : 0 ≤ M' := (abs_nonneg _).trans (hK σ)
    exact mul_le_mul (mul_le_mul (hM σ) (hK σ) (abs_nonneg _) h0) (h₂ σ) (abs_nonneg _)
      (mul_nonneg h0 h0')
  refine congrArg (· / partition H) ?_
  have e1 := integral_graft hab S (Φ := fun σ => G σ * look hab H F S σ * Real.exp (H σ))
    ((hm.mul hl.measurable).mul hH.rexp.measurable) (hb h₃)
  have e2 := integral_graft hab S (Φ := fun σ => G σ * F σ * Real.exp (H σ))
    ((hm.mul hF.measurable).mul hH.rexp.measurable) (hb h₁)
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [hG.graft hab, (known_look (S := S) hab).graft hab, mul_assoc, integral_const_mul]
  rw [← look_mul_weight hab hH σ, weight]

theorem mean_look (hH : Continuous H) (hF : Continuous F) :
    mean H (look hab H F S) = mean H F := by
  simpa only [one_mul] using mean_known_look (S := S) (G := fun _ => 1) (M := 1) hab hH hF
    (fun _ _ _ => rfl) measurable_const (fun _ => by simp)

omit [DecidableEq I] in
theorem mean_sub_continuous (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) :
    mean H (fun σ => F σ - G σ) = mean H F - mean H G := by
  have := law_probability (N := N) hH
  simp only [mean_eq_integral]
  exact integral_sub (integrable_continuous hF) (integrable_continuous hG)

omit [DecidableEq I] in
theorem eq_zero_of_mean_sq (hH : Continuous H) (hF : Continuous F)
    (h : mean H (fun σ => F σ * F σ) = 0) (σ : I → Spin N) : F σ = 0 := by
  by_contra hn
  have : (prior I N).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : I => sphereLaw N)
  have hc : Continuous fun σ => F σ * F σ * Real.exp (H σ) := (hF.mul hF).mul hH.rexp
  have hp := hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := prior I N) (x := σ)
    (.of_compactSpace _) (fun τ => mul_nonneg (mul_self_nonneg _) (Real.exp_nonneg _))
      (mul_ne_zero (mul_ne_zero hn hn) (Real.exp_ne_zero _))
  exact (div_pos hp (LeeYang.partition_pos hH)).ne' h

/-- Reading fewer sites averages the conditional mean. -/
theorem look_look (hH : Continuous H) (hF : Continuous F) (hs : S ⊆ S') (σ : I → Spin N) :
    look hab H (look hab H F S') S σ = look hab H F S σ := by
  have h' := continuous_look (S := S') hab hH hF
  have h1 := continuous_look (S := S) hab hH h'
  have h2 := continuous_look (S := S) hab hH hF
  refine sub_eq_zero.mp (eq_zero_of_mean_sq hH (h1.sub h2) ?_ σ)
  have hk : Known a b S fun σ => look hab H (look hab H F S') S σ - look hab H F S σ :=
    fun σ τ h => by simp only [known_look hab σ τ h]
  obtain ⟨M, hM⟩ := exists_bound (h1.sub h2)
  have e1 := mean_known_look hab hH h' hk (h1.sub h2).measurable hM
  have e2 := mean_known_look hab hH hF hk (h1.sub h2).measurable hM
  have e3 := mean_known_look hab hH hF (hk.mono hs) (h1.sub h2).measurable hM
  have e4 := mean_sub_continuous hH ((h1.sub h2).mul h1) ((h1.sub h2).mul h2)
  refine (congrArg (mean H) (funext fun σ => ?_)).trans (e4.trans ?_)
  · simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  · exact sub_eq_zero.mpr ((e1.trans e3).trans e2.symm)

variable {φ : ℝ → ℝ}

/-- Conditional Jensen inequality with a nonnegative factor which depends on the read
projections. -/
theorem mean_convex_look_le (hH : Continuous H) (hF : Continuous F)
    (hc : ConvexOn ℝ Set.univ φ) (hφ : Continuous φ) (hG : Known a b S G) (hm : Measurable G)
    (h0 : ∀ σ, 0 ≤ G σ) {M : ℝ} (hM : ∀ σ, |G σ| ≤ M) :
    mean H (fun σ => G σ * φ (look hab H F S σ)) ≤ mean H (fun σ => G σ * φ (F σ)) := by
  have hl := continuous_look (S := S) hab hH hF
  have hl' := continuous_look (S := S) hab hH (hφ.comp hF)
  obtain ⟨M₁, h₁⟩ := exists_bound (hφ.comp hl)
  obtain ⟨M₂, h₂⟩ := exists_bound hl'
  have hb {K : (I → Spin N) → ℝ} {M' : ℝ} (hK : ∀ σ, |K σ| ≤ M') (σ : I → Spin N) :
      |G σ * K σ| ≤ M * M' := by
    rw [abs_mul]
    exact mul_le_mul (hM σ) (hK σ) (abs_nonneg _) ((abs_nonneg _).trans (hM σ))
  rw [← mean_known_look (F := fun σ => φ (F σ)) hab hH (hφ.comp hF) hG hm hM]
  exact mean_mono hH (hm.mul (hφ.comp hl).measurable) (hm.mul hl'.measurable) (hb h₁) (hb h₂)
    fun σ => mul_le_mul_of_nonneg_left (convex_look_le hab hH hF hc hφ σ) (h0 σ)

/-- The same comparison between two sets of sites. -/
theorem mean_convex_look_mono (hH : Continuous H) (hF : Continuous F)
    (hc : ConvexOn ℝ Set.univ φ) (hφ : Continuous φ) (hG : Known a b S G) (hm : Measurable G)
    (h0 : ∀ σ, 0 ≤ G σ) {M : ℝ} (hM : ∀ σ, |G σ| ≤ M) (hs : S ⊆ S') :
    mean H (fun σ => G σ * φ (look hab H F S σ)) ≤
      mean H (fun σ => G σ * φ (look hab H F S' σ)) := by
  simpa only [look_look hab hH hF hs] using
    mean_convex_look_le hab hH (continuous_look (S := S') hab hH hF) hc hφ hG hm h0 hM

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
