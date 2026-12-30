module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Tangent
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Positivity

/-! A spatial source family with fixed compact support can be
integrated against the point sensor and differentiated inside the
field. The same statement holds for any fixed continuous mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Stress.Fixed
open Equator.Quiet.Profile (amp amp_pos)

structure Curve (f g : ℝ → Point 2 → ℝ) : Prop where
  value : Continuous (Function.uncurry f)
  slope : Continuous (Function.uncurry g)
  has : ∀ t x, HasDerivAt (fun r => f r x) (g t x) t
  compact : ∃ K : Set (Point 2), IsCompact K ∧ ∀ t x, x ∉ K → f t x = 0 ∧ g t x = 0

namespace Curve

variable {F : Frame} {f g : ℝ → Point 2 → ℝ} (h : Curve f g)
include h

theorem mask {a : Point 2 → ℝ} (ha : Continuous a) :
    Curve (fun t x => f t x * a x) (fun t x => g t x * a x) := by
  refine ⟨h.value.mul (ha.comp continuous_snd), h.slope.mul (ha.comp continuous_snd),
    fun t x => (h.has t x).mul_const (a x), ?_⟩
  obtain ⟨K, hK, hk⟩ := h.compact
  exact ⟨K, hK, fun t x hx => by simp only [(hk t x hx).1, (hk t x hx).2, zero_mul, and_self]⟩

theorem continuous_value (t : ℝ) : Continuous (f t) :=
  h.value.comp (continuous_const.prodMk continuous_id)

theorem continuous_slope (t : ℝ) : Continuous (g t) :=
  h.slope.comp (continuous_const.prodMk continuous_id)

theorem integrated (t : ℝ) : Integrable (f t) ∧ Integrable (g t) := by
  obtain ⟨K, hK, hk⟩ := h.compact
  exact ⟨(h.continuous_value t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK fun x hx => Classical.byContradiction fun h =>
      hx (hk t x h).1), (h.continuous_slope t).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK fun x hx => Classical.byContradiction fun h =>
          hx (hk t x h).2)⟩

theorem envelope (a b : ℝ) :
    ∃ B : Point 2 → ℝ, Integrable B ∧ 0 ≤ B ∧
      ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ B x ∧ |g t x| ≤ B x := by
  obtain ⟨K, hK, hk⟩ := h.compact
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).prod hK
    |>.exists_bound_of_continuousOn (h.value.abs.add h.slope.abs).continuousOn
  refine ⟨K.indicator (fun _ => |C|),
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet,
    fun _ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _, ?_⟩
  intro t ht x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    have hv : ‖|f t x| + |g t x|‖ ≤ C := hC (t, x) ⟨ht, hx⟩
    rw [Real.norm_of_nonneg (by positivity)] at hv
    have hu := hv.trans (le_abs_self C)
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hu,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hu⟩
  · simp only [Set.indicator_of_notMem hx, (hk t x hx).1, (hk t x hx).2, abs_zero,
      le_refl, and_self]

theorem field_derivative (hρ : 0 < F.ρ) (t : ℝ) (σ : SpinConfiguration 2) :
    HasDerivAt (fun r => F.field (f r) σ) (F.field (g t) σ) t := by
  obtain ⟨B, hi, hB, hb⟩ := h.envelope (t - 1) (t + 1)
  have hn : Icc (t - 1) (t + 1) ∈ 𝓝 t :=
    Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_of_pos_right _ one_pos)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => f r x * F.point x σ) (F' := fun r x => g r x * F.point x σ)
    (bound := fun x => B x * (amp F.ν F.t)⁻¹) hn
    (Eventually.of_forall fun r => (point_integrable hρ (h.integrated r).1 σ).aestronglyMeasurable)
    (point_integrable hρ (h.integrated t).1 σ)
    (point_integrable hρ (h.integrated t).2 σ).aestronglyMeasurable ?_
    (hi.mul_const _) (Eventually.of_forall fun x r _ => (h.has r x).mul_const (F.point x σ))).2
  filter_upwards with x
  intro r hr
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hb r hr x).2 (point_le hρ x σ) (abs_nonneg _) (hB x)

theorem field (hρ : 0 < F.ρ) : Tangent (fun t => F.field (f t)) (fun t => F.field (g t)) := by
  refine ⟨fun t => field_measurable _ (h.continuous_value t).measurable,
    fun t => field_measurable _ (h.continuous_slope t).measurable, h.field_derivative hρ, ?_⟩
  obtain ⟨B, hi, hB, hb⟩ := h.envelope (-1) 1
  have ha := (inv_pos.mpr (amp_pos F.ν F.t)).le
  refine ⟨(∫ x, B x) * (amp F.ν F.t)⁻¹, mul_nonneg (integral_nonneg hB) ha, ?_⟩
  intro t ht σ
  obtain ⟨hf, hg⟩ := h.integrated t
  exact ⟨(field_le hρ hf σ).trans (mul_le_mul_of_nonneg_right
    (integral_mono hf.abs hi fun x => (hb t ht x).1) ha),
    (field_le hρ hg σ).trans (mul_le_mul_of_nonneg_right
      (integral_mono hg.abs hi fun x => (hb t ht x).2) ha)⟩

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
