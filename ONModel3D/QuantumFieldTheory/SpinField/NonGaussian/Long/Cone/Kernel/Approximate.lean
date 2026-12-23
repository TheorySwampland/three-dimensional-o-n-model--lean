module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Construct
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! A measurable rate that is bounded with bounded support is an almost sure limit of test potentials with common bounds and common support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

variable {w : Space → ℝ≥0∞} {M : ℝ≥0∞} {t : ℝ}

theorem exists_window (t : ℝ) : ∃ χ, Test χ ∧ (∀ z, χ z ≤ 1) ∧ (∀ z ∈ ball (0:Space) t, χ z = 1) ∧
    ∀ z, z ∉ ball (0:Space) (|t|+2) → χ z = 0 := by
  let β : ContDiffBump (0:Space) := ⟨|t|+1,|t|+2,by positivity,by linarith⟩
  refine ⟨β,⟨β.continuous,β.hasCompactSupport,fun y => β.nonneg⟩,fun z => β.le_one,
    fun z hz => β.one_of_mem_closedBall ?_,fun z hz => β.zero_of_le_dist (not_lt.mp hz)⟩
  exact mem_closedBall.mpr ((mem_ball.mp hz).le.trans ((le_abs_self t).trans (by simp [β])))

private theorem clip {a g C χ : ℝ} (ha : 0 ≤ a) (hC : a ≤ C) (h₀ : 0 ≤ χ) (h₁ : χ ≤ 1)
    (hz : χ = 1 ∨ a = 0) : |min (max g 0) C * χ - a| ≤ |a-g| := by
  have hk : |min (max g 0) C - a| ≤ |a-g| := by
    rw [abs_sub_comm a g]
    have hc := ha.trans hC
    refine abs_le.mpr ⟨?_,?_⟩
    · rcases le_total g 0 with hg|hg
      · rw [max_eq_right hg,min_eq_left hc,zero_sub,neg_le_neg_iff]
        rw [abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left hg]
        rcases le_total g C with hh|hh
        · rw [min_eq_left hh]; exact neg_abs_le _
        · rw [min_eq_right hh]; linarith [abs_nonneg (g-a)]
    · rcases le_total g 0 with hg|hg
      · rw [max_eq_right hg,min_eq_left hc]; linarith [abs_nonneg (g-a)]
      · rw [max_eq_left hg]
        exact (sub_le_sub_right (min_le_left _ _) _).trans (le_abs_self _)
  rcases hz with hz|hz
  · rwa [hz,mul_one]
  · subst hz
    rw [sub_zero] at hk ⊢
    rw [abs_mul,abs_of_nonneg h₀]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans hk

/-- Common bounds for a sequence of tests converging almost everywhere to the rate. -/
theorem Small.approximate (hw : Small w M t) : ∃ v : ℕ → Space → ℝ, (∀ n, Test (v n)) ∧
    (∀ n, Small (rate (v n)) M (|t|+2)) ∧
    ∀ᵐ z, Tendsto (fun n => rate (v n) z) atTop (𝓝 (w z)) := by
  let a : Space → ℝ := fun z => (w z).toReal
  let C := M.toReal
  have hfin (z : Space) : w z ≠ ∞ := ne_top_of_le_ne_top hw.finite (hw.le z)
  have ha (z : Space) : 0 ≤ a z := ENNReal.toReal_nonneg
  have hC (z : Space) : a z ≤ C := ENNReal.toReal_mono hw.finite (hw.le z)
  have hz (z : Space) (hz : z ∉ ball (0:Space) t) : a z = 0 := by simp [a,hw.zero z hz]
  have hma : Measurable a := hw.measurable.ennreal_toReal
  have hia : Integrable a := by
    have hs : Function.support a ⊆ ball 0 t := fun z h => by
      by_contra hn
      exact h (hz z hn)
    refine (integrableOn_iff_integrable_of_support_subset hs).mp ?_
    refine Measure.integrableOn_of_bounded measure_ball_lt_top.ne hma.aestronglyMeasurable
      (M := C) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (ha z)]
    exact hC z
  obtain ⟨χ,hχ,h₁,hone,hout⟩ := exists_window t
  have hg (n : ℕ) := hia.exists_hasCompactSupport_lintegral_sub_le
    (ε := (2⁻¹:ℝ≥0∞)^n) (pow_ne_zero _ (by simp))
  choose g hgc hge hgcont hgi using hg
  let v : ℕ → Space → ℝ := fun n z => min (max (g n z) 0) C * χ z
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hv (n : ℕ) : Test (v n) := by
    refine ⟨((hgcont n).max continuous_const |>.min continuous_const).mul hχ.continuous,
      hχ.compact.mul_left,fun z => mul_nonneg (le_min (le_max_right _ _) hC0) (hχ.nonneg z)⟩
  have hvC (n : ℕ) (z : Space) : v n z ≤ C :=
    (mul_le_of_le_one_right (le_min (le_max_right _ _) hC0) (h₁ z)).trans (min_le_right _ _)
  refine ⟨v,hv,fun n => ⟨(hv n).continuous.measurable.ennreal_ofReal,hw.finite,fun z => ?_,
    fun z hz => ?_⟩,?_⟩
  · exact (ENNReal.ofReal_le_ofReal (hvC n z)).trans (ENNReal.ofReal_toReal hw.finite).le
  · simp [rate,v,hout z hz]
  have hle (n : ℕ) (z : Space) : ‖v n z - a z‖ₑ ≤ ‖a z - g n z‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (clip (ha z) (hC z) (hχ.nonneg z) (h₁ z) ?_)
    by_cases h : z ∈ ball (0:Space) t
    · exact .inl (hone z h)
    · exact .inr (hz z h)
  have hmv (n : ℕ) : Measurable fun z => ‖v n z - a z‖ₑ :=
    ((hv n).continuous.measurable.sub hma).eNorm
  have hsum : (∫⁻ z, ∑' n, ‖v n z - a z‖ₑ) ≠ ∞ := by
    rw [lintegral_tsum fun n => (hmv n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum
      (fun n => (lintegral_mono (hle n)).trans (hge n) :
        (fun n => ∫⁻ z, ‖v n z - a z‖ₑ) ≤ fun n => (2⁻¹:ℝ≥0∞)^n))
    rw [ENNReal.tsum_geometric]
    simp
  filter_upwards [ae_lt_top (Measurable.tsum hmv) hsum] with z h
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne
  have hr : Tendsto (fun n => v n z) atTop (𝓝 (a z)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [eDist_eq_eNorm_sub] using ht
  have he := (ENNReal.continuous_ofReal.tendsto _).comp hr
  rwa [show ENNReal.ofReal (a z) = w z from ENNReal.ofReal_toReal (hfin z)] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
