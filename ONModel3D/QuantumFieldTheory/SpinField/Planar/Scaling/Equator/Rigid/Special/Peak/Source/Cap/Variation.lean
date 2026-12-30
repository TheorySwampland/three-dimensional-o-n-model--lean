module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local bound for the two separated insertions controls the
difference of the responses on the whole chart and the annulus.
Only directions vanishing at the fixed insertion are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos
open scoped ContDiff

structure Variation (F : PairField) (d : ℝ) : Prop where
  plane : ∀ T > 0, ∀ ρ > 0, ∀ n : ℝ, ∀ z ≠ 0, DifferentiableAt ℝ
    (surface F d T z (direction ρ z) (localized n ρ z)) 0
  section_measurable : ∀ T > 0, ∀ ρ > 0, ∀ n t : ℝ,
    Measurable (fun z => profile F d T z (localized n ρ z) t)
  contact : ∀ T > 0, ∀ ε > 0, ∃ C ≥ 0, ∀ z : Point 2, ε ≤ chord 0 z →
    ∀ b : Point 2 → ℝ, ContDiff ℝ ∞ b → (∃ B : ℝ, ∀ q, |b q| ≤ B) → b 0 = 0 →
    Integrable (oscillation z b) area → |slope F d T z b| ≤ density 3 z * (C * cost z b)

theorem ae_chart {P : Point 2 → Prop} (hp : ∀ᵐ z ∂area, P z) : ∀ᵐ z ∂volume, P z := by
  rw [area, ae_withDensity_iff (smooth_weight 3).continuous.measurable.ennreal_ofReal] at hp
  filter_upwards [hp] with z hz
  exact hz (ENNReal.ofReal_pos.mpr (density_pos 3 z)).ne'

private theorem log_bounded {ρ : ℝ} (hρ : 0 < ρ) (z q : Point 2) :
    |chordLog ρ z q| ≤ -log (ρ / (1 + ρ)) := by
  have hh := chord_mem z q
  have h₁ : ρ / (1 + ρ) ≤ 1 - chord z q / (4 * (1 + ρ)) := by
    field_simp
    linarith only [hh.2]
  have h₂ := sub_le_self (1 : ℝ) (div_nonneg hh.1 (by positivity : 0 ≤ 4 * (1 + ρ)))
  have h₃ : 0 < ρ / (1 + ρ) := by positivity
  rw [chordLog, abs_of_nonpos (log_nonpos (h₃.le.trans h₁) h₂)]
  exact neg_le_neg (log_le_log h₃ h₁)

theorem omitted_bounded (n : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : Point 2) :
    ∃ B : ℝ, ∀ q, |omitted n ρ z q| ≤ B := by
  refine ⟨-log (ρ / (1 + ρ)) + (-log (ρ / (1 + ρ)) + -log (ρ / (1 + ρ))), fun q =>
    (omitted_le n ρ z q).trans ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (log_bounded hρ _ _)
    ((abs_sub _ _).trans (add_le_add (log_bounded hρ _ _) (log_bounded hρ _ _))))

variable {F : PairField} {d T ε ρ : ℝ}

theorem Variation.omitted_eq (h : Variation F d) (hT : 0 < T) (hρ : 0 < ρ)
    (n : ℝ) {z : Point 2} (hz : z ≠ 0) :
    exchanged F d T ρ z - slope F d T z (localized n ρ z) = slope F d T z (omitted n ρ z) := by
  have he : omitted n ρ z = direction ρ z - localized n ρ z := by
    funext q
    rw [omitted, Pi.sub_apply, localized, sub_mul, one_mul]
  rw [he, slope_sub (h.plane T hT ρ hρ n z hz), slope_direction]

theorem Variation.outside_bound (h : Variation F d) (hT : 0 < T) (hε : 0 < ε) :
    ∃ G : ℝ → Point 2 → ℝ, (∀ n, Integrable (G n)) ∧
      Tendsto (fun n => ∫ z, G n z) atTop (𝓝 0) ∧ ∀ n : ℝ, ∀ ρ > 0, ∀ᵐ z ∂volume,
      ‖outside ε z * exchanged F d T ρ z -
        outside ε z * slope F d T z (localized n ρ z)‖ ≤ G n z := by
  obtain ⟨C, hC, hc⟩ := h.contact _ hT _ hε
  obtain ⟨H, hi, hl, hh⟩ := uniform_cost
  refine ⟨fun n z => density 3 z * (C * H n z),
    fun n => integrable_area.mp ((hi n).const_mul C), ?_, ?_⟩
  · have ht := hl.const_mul C
    rw [mul_zero] at ht
    exact ht.congr fun n => by rw [← integral_const_mul, integral_area]
  · intro n ρ hρ
    filter_upwards [ae_chart (hh n ρ hρ), Measure.ae_ne volume (0 : Point 2)] with z he hz
    rw [← mul_sub, h.omitted_eq hT hρ n hz, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (outside_mem ε z).1]
    rcases le_total ε (chord 0 z) with hz' | hz'
    · have hs : ContDiff ℝ ∞ (omitted n ρ z) :=
        (contDiff_const.sub (window_smooth n)).mul (direction_smooth hρ z)
      have ho := hc z hz' _ hs (omitted_bounded n hρ z)
        (by rw [omitted, direction_first, mul_zero]) he.1
      exact (mul_le_of_le_one_left (abs_nonneg _) (outside_mem ε z).2).trans
        (ho.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he.2 hC)
          (density_pos _ _).le))
    · rw [outside_zero hε hz', zero_mul]
      exact mul_nonneg (density_pos _ _).le (mul_nonneg hC ((cost_nonneg _ _).trans he.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
