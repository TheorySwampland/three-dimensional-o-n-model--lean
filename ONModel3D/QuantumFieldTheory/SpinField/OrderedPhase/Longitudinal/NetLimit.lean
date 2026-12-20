module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BoundedNet
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniformity over bounded Lipschitz tests in longitudinal-zero/sparse.md,
lines 83–87. A net of accuracy δ is used on the ball of radius δ⁻¹.
Outside the ball the quadratic moments of the two readings control the error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter MeasureTheory
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] {C δ : ℝ}

private theorem abs_le_const_add_square (a : ℝ) : |a| ≤ 1 + a^2 := by
  nlinarith only [abs_nonneg a, sq_abs a, two_mul_le_add_sq (1 : ℝ) |a|]

private theorem net_pointwise (hδ : 0 < δ) {f g : E → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ x, |g x| ≤ 1) (hfg : ∀ x, ‖x‖ ≤ δ⁻¹ → |g x - f x| < δ) (a : ℝ) (x : E) :
    |a * g x - a * f x| ≤ δ * (1 + a^2 + ‖x‖^2) := by
  rw [← mul_sub, abs_mul]
  by_cases hx : ‖x‖ ≤ δ⁻¹
  · rw [mul_comm]
    exact mul_le_mul (hfg x hx).le
      ((abs_le_const_add_square a).trans (le_add_of_nonneg_right (sq_nonneg _)))
      (abs_nonneg _) hδ.le
  have hlarge : 1 ≤ δ * ‖x‖ := by
    rw [← div_le_iff₀' hδ, one_div]
    exact (lt_of_not_ge hx).le
  have hq : 2 * |a| * ‖x‖ ≤ 1 + a^2 + ‖x‖^2 := by
    linarith only [two_mul_le_add_sq |a| ‖x‖, sq_abs a]
  calc
    _ ≤ |a| * (1 + 1) := mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hg x) (hf x))) (abs_nonneg _)
    _ ≤ δ * (2 * |a| * ‖x‖) := by
      linarith only [mul_le_mul_of_nonneg_left hlarge (abs_nonneg a)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le

variable [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem net_integral {z : Ω → E} {B : Ω → ℝ} {f g : E → ℝ}
    (hz : Measurable z) (hB : Measurable B)
    (hz₂ : Integrable (fun x => ‖z x‖^2) μ ∧ (∫ x, ‖z x‖^2 ∂μ) ≤ C)
    (hB₂ : Integrable (fun x => (B x)^2) μ ∧ (∫ x, (B x)^2 ∂μ) ≤ C)
    (hδ : 0 < δ) (hf : ∀ x, |f x| ≤ 1) (hfc : Continuous f)
    (hg : ∀ x, |g x| ≤ 1) (hgc : Continuous g)
    (hfg : ∀ x, ‖x‖ ≤ δ⁻¹ → |g x - f x| < δ) :
    |(∫ x, B x * g (z x) ∂μ) - ∫ x, B x * f (z x) ∂μ| ≤ δ * (1 + |C| + |C|) := by
  have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  have h2 : Integrable (fun x => 1 + (B x)^2) μ := h1.add hB₂.1
  have hBi : Integrable B μ := h2.mono' hB.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (abs_le_const_add_square _))
  have hi (u : E → ℝ) (hu : ∀ x, |u x| ≤ 1) (huc : Continuous u) :
      Integrable (fun x => B x * u (z x)) μ :=
    hBi.mul_bdd (g := fun x => u (z x)) (huc.measurable.comp hz).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hu _))
  rw [← integral_sub (hi g hg hgc) (hi f hf hfc)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, δ * (1 + (B x)^2 + ‖z x‖^2) ∂μ :=
      integral_mono ((hi g hg hgc).sub (hi f hf hfc)).abs
        ((h2.add hz₂.1).const_mul δ) (fun x => net_pointwise hδ hf hg hfg _ _)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add h2 hz₂.1, integral_add h1 hB₂.1,
        integral_const, probReal_univ, one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add le_rfl (hB₂.2.trans (le_abs_self C))) (hz₂.2.trans (le_abs_self C))) hδ.le

theorem uniform_lipschitz_limit [ProperSpace E] {ι : Type*} {l : Filter ι}
    {z : ι → Ω → E} {B : ι → Ω → ℝ} {K : ℝ≥0}
    (hz : ∀ i, Measurable (z i)) (hB : ∀ i, Measurable (B i))
    (hz₂ : ∀ᶠ i in l, Integrable (fun x => ‖z i x‖^2) μ ∧ (∫ x, ‖z i x‖^2 ∂μ) ≤ C)
    (hB₂ : ∀ᶠ i in l, Integrable (fun x => (B i x)^2) μ ∧ (∫ x, (B i x)^2 ∂μ) ≤ C)
    (htest : ∀ f : E → ℝ, (∀ x, |f x| ≤ 1) → LipschitzWith K f →
      Tendsto (fun i => ∫ x, B i x * f (z i x) ∂μ) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ g : E → ℝ, (∀ x, |g x| ≤ 1) → LipschitzWith K g →
      |∫ x, B i x * g (z i x) ∂μ| < ε := by
  let δ := (ε / 2) / (1 + |C| + |C|)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * (1 + |C| + |C|) = ε / 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨S, hs, hn⟩ := exists_bounded_net E K δ⁻¹ hδ
  have hall : ∀ᶠ i in l, ∀ f ∈ S, |∫ x, B i x * f (z i x) ∂μ| < ε / 2 := by
    refine (eventually_all_finset S).mpr fun f hf => ?_
    have ht := (htest f (hs f hf).1 (hs f hf).2).abs
    rw [abs_zero] at ht
    exact ht.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hz₂, hB₂, hall] with i hzi hBi hi
  intro g hg hL
  obtain ⟨f, hf, hgf⟩ := hn g hg hL
  have hu := net_integral (hz i) (hB i) hzi hBi hδ (hs f hf).1
    (hs f hf).2.continuous hg hL.continuous hgf
  rw [he, abs_le] at hu
  have hv := abs_lt.mp (hi f hf)
  exact abs_lt.mpr ⟨by linarith only [hu.1, hv.1], by linarith only [hu.2, hv.2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
