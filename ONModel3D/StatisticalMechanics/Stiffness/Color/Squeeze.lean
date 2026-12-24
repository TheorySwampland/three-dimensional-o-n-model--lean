module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Near
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two criteria for near functions. A one-sided continuous bound together with the
means is enough, and a factor which vanishes on a null set can be removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open scoped Topology

namespace Near

variable {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {l : Filter ι} {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω}
  {X : ι → Ω → ℝ} {X' : Ω → ℝ} {C : ℝ}

/-- Continuous lower bounds with almost the mean of the limit, and an upper bound
of the means. -/
theorem of_lower (hμ : Tendsto μ l (𝓝 ν)) (hi : ∀ᶠ p in l, Integrable (X p) (μ p).toMeasure)
    (hi' : Integrable X' ν.toMeasure)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l, ∫ σ, X p σ ∂(μ p).toMeasure ≤ ∫ σ, X' σ ∂ν.toMeasure + ε)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Y : C(Ω, ℝ), (∀ᶠ p in l, ∀ σ, Y σ ≤ X p σ + ε) ∧
      (∀ σ, Y σ ≤ X' σ) ∧ ∫ σ, X' σ ∂ν.toMeasure ≤ ∫ σ, Y σ ∂ν.toMeasure + ε) :
    Near l μ ν X X' := by
  refine ⟨hi, hi', fun ε hε => ?_⟩
  have hε' : 0 < ε / 5 := by positivity
  obtain ⟨Y, h1, h2, h3⟩ := h (ε / 5) hε'
  refine ⟨Y, ?_, ?_⟩
  · filter_upwards [hi, h1, hm _ hε', Metric.tendsto_nhds.mp (tendsto_map hμ Y) _ hε']
      with p a b c d
    have hs := a.sub (integrable_map Y (μ p))
    have h4 := integral_mono (f := fun σ => |X p σ - Y σ|)
      (g := fun σ => X p σ - Y σ + 2 * (ε / 5)) hs.abs (hs.add (integrable_const _)) fun σ => by
        have := b σ
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h5 : ∫ σ, (X p σ - Y σ + 2 * (ε / 5)) ∂(μ p).toMeasure =
        ∫ σ, X p σ ∂(μ p).toMeasure - ∫ σ, Y σ ∂(μ p).toMeasure + 2 * (ε / 5) := by
      rw [integral_add (f := fun σ => X p σ - Y σ) hs (integrable_const _),
        integral_sub a (integrable_map Y (μ p))]
      simp
    have h6 := abs_lt.mp d
    rw [h5] at h4
    linarith [h6.1, h6.2]
  · have h4 : ∫ σ, |X' σ - Y σ| ∂ν.toMeasure = ∫ σ, X' σ ∂ν.toMeasure - ∫ σ, Y σ ∂ν.toMeasure := by
      rw [← integral_sub hi' (integrable_map Y ν)]
      exact integral_congr_ae (.of_forall fun σ => abs_of_nonneg (sub_nonneg.mpr (h2 σ)))
    linarith

theorem of_neg (h : Near l μ ν (fun p σ => -X p σ) fun σ => -X' σ) : Near l μ ν X X' := by
  have k := h.mul_continuous (.const Ω (-1))
  exact k.congr (.of_forall fun p => funext fun σ => by simp) (funext fun σ => by simp)

/-- Continuous upper bounds with almost the mean of the limit, and a lower bound
of the means. -/
theorem of_upper (hμ : Tendsto μ l (𝓝 ν)) (hi : ∀ᶠ p in l, Integrable (X p) (μ p).toMeasure)
    (hi' : Integrable X' ν.toMeasure)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l, ∫ σ, X' σ ∂ν.toMeasure ≤ ∫ σ, X p σ ∂(μ p).toMeasure + ε)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Y : C(Ω, ℝ), (∀ᶠ p in l, ∀ σ, X p σ ≤ Y σ + ε) ∧
      (∀ σ, X' σ ≤ Y σ) ∧ ∫ σ, Y σ ∂ν.toMeasure ≤ ∫ σ, X' σ ∂ν.toMeasure + ε) :
    Near l μ ν X X' := by
  refine of_neg (of_lower hμ (hi.mono fun p hp => hp.neg) hi'.neg (fun ε hε => ?_) fun ε hε => ?_)
  · filter_upwards [hm ε hε] with p hp
    rw [integral_neg, integral_neg]
    linarith
  · obtain ⟨Y, h1, h2, h3⟩ := h ε hε
    refine ⟨-Y, h1.mono fun p hp σ => ?_, fun σ => neg_le_neg (h2 σ), ?_⟩
    · have := hp σ
      rw [ContinuousMap.neg_apply]
      linarith
    · simp only [ContinuousMap.neg_apply, integral_neg]
      linarith

omit [CompactSpace Ω] in
/-- The defect of the cutoff of a positive factor is small in mean. -/
theorem exists_cutoff (a : C(Ω, ℝ)) (h0 : ∀ σ, 0 ≤ a σ) (ha : ∀ᵐ σ ∂ν.toMeasure, 0 < a σ)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∫ σ, (1 - a σ / max δ (a σ)) ∂ν.toMeasure < ε := by
  have hδ (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  have hc {δ : ℝ} (h : 0 < δ) : Continuous fun σ => 1 - a σ / max δ (a σ) :=
    continuous_const.sub (a.continuous.div (continuous_const.max a.continuous)
      fun σ => (h.trans_le (le_max_left _ _)).ne')
  have h : Tendsto (fun n : ℕ => ∫ σ, (1 - a σ / max (1 / ((n:ℝ) + 1)) (a σ)) ∂ν.toMeasure) atTop
      (𝓝 (∫ _, (0:ℝ) ∂ν.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hc (hδ n)).aestronglyMeasurable) (integrable_const _)
        (fun n => .of_forall fun σ => ?_) ?_
    · have h1 : 0 < max (1 / ((n:ℝ) + 1)) (a σ) := (hδ n).trans_le (le_max_left _ _)
      have h2 : a σ / max (1 / ((n:ℝ) + 1)) (a σ) ≤ 1 := (div_le_one h1).mpr (le_max_right _ _)
      have h3 : 0 ≤ a σ / max (1 / ((n:ℝ) + 1)) (a σ) := div_nonneg (h0 σ) h1.le
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
    · filter_upwards [ha] with σ hσ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hσ]
        with n hn
      rw [max_eq_right hn.le, div_self hσ.ne', sub_self]
  rw [integral_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const hε).exists
  exact ⟨_, hδ n, hn⟩

/-- A continuous factor which is almost surely positive in the limit can be removed. -/
theorem of_mul (hμ : Tendsto μ l (𝓝 ν)) (a : C(Ω, ℝ)) (h0 : ∀ σ, 0 ≤ a σ)
    (ha : ∀ᵐ σ ∂ν.toMeasure, 0 < a σ) (hC : 0 ≤ C)
    (hi : ∀ᶠ p in l, Integrable (X p) (μ p).toMeasure) (hi' : Integrable X' ν.toMeasure)
    (hb : ∀ᶠ p in l, ∀ σ, |X p σ| ≤ C) (hb' : ∀ σ, |X' σ| ≤ C)
    (h : Near l μ ν (fun p σ => a σ * X p σ) fun σ => a σ * X' σ) : Near l μ ν X X' := by
  refine ⟨hi, hi', fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := exists_cutoff (ν := ν) a h0 ha (ε := ε / (2 * (C + 1))) (by positivity)
  obtain ⟨Y, h1, h2⟩ := h.approximate (δ * (ε / 2)) (by positivity)
  have hm (σ : Ω) : 0 < max δ (a σ) := hδ.trans_le (le_max_left _ _)
  have hc : Continuous fun σ => (max δ (a σ))⁻¹ :=
    (continuous_const.max a.continuous).inv₀ fun σ => (hm σ).ne'
  let θ : C(Ω, ℝ) := ⟨fun σ => 1 - a σ / max δ (a σ), continuous_const.sub
    (a.continuous.div (continuous_const.max a.continuous) fun σ => (hm σ).ne')⟩
  have key {ρ : ProbabilityMeasure Ω} {f : Ω → ℝ} (hf : Integrable f ρ.toMeasure)
      (hfC : ∀ σ, |f σ| ≤ C) (hY : ∫ σ, |a σ * f σ - Y σ| ∂ρ.toMeasure ≤ δ * (ε / 2))
      (hθ : ∫ σ, θ σ ∂ρ.toMeasure ≤ ε / (2 * (C + 1))) :
      ∫ σ, |f σ - (⟨_, hc⟩ * Y : C(Ω, ℝ)) σ| ∂ρ.toMeasure ≤ ε := by
    have i0 : Integrable (fun σ => a σ * f σ) ρ.toMeasure :=
      hf.bdd_mul (c := ‖a‖) a.continuous.aestronglyMeasurable (.of_forall a.norm_coe_le_norm)
    have i1 := (integrable_map θ ρ).const_mul C
    have i2 := ((i0.sub (integrable_map Y ρ)).abs).const_mul δ⁻¹
    refine (integral_mono (hf.sub (integrable_map _ ρ)).abs (i1.add i2) fun σ => ?_).trans
      ((integral_add i1 i2).trans_le ?_)
    · simp only [Pi.add_apply, Pi.sub_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk, θ]
      have hm' := (hm σ).ne'
      have e : f σ - (max δ (a σ))⁻¹ * Y σ = f σ * (1 - a σ / max δ (a σ)) +
          (max δ (a σ))⁻¹ * (a σ * f σ - Y σ) := by
        field_simp
        ring
      have h4 : 0 ≤ 1 - a σ / max δ (a σ) := sub_nonneg.mpr ((div_le_one (hm σ)).mpr (le_max_right _ _))
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · rw [abs_of_nonneg h4]
        exact mul_le_mul_of_nonneg_right (hfC σ) h4
      · rw [abs_of_pos (inv_pos.mpr (hm σ))]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (le_max_left _ _)) (abs_nonneg _)
    · rw [integral_const_mul, integral_const_mul, ← add_halves ε]
      refine add_le_add ((mul_le_mul_of_nonneg_left hθ hC).trans ?_)
        ((mul_le_mul_of_nonneg_left hY (inv_pos.mpr hδ).le).trans_eq
          (inv_mul_cancel_left₀ hδ.ne' _))
      have e : C * (ε / (2 * (C + 1))) = C / (C + 1) * (ε / 2) := by field_simp
      rw [e]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨⟨_, hc⟩ * Y, ?_, key hi' hb' h2 hd.le⟩
  filter_upwards [hi, hb, h1, (tendsto_map hμ θ).eventually_lt_const hd] with p b c d e
    using key b c d e.le

end Near

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
