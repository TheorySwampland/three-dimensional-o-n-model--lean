module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Transport
import Mathlib.Tactic.Positivity

/-! The contact seminorm is continuous in the moving insertion.
The inverse power in the majorant is below the dimension after
using one Lipschitz difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open scoped ContDiff

theorem smooth_chord (p : Point 2) : ContDiff ℝ ∞ (chord p) := by
  have hd : ContDiff ℝ ∞ (fun x : Point 2 =>
      (1 + radius p ^ 2 / 4) * (1 + radius x ^ 2 / 4)) :=
    contDiff_const.mul (contDiff_const.add (smooth_radius.div_const 4))
  exact (smooth_radius.comp (contDiff_const.sub contDiff_id)).div hd (fun _ => by positivity)

private def term (b : Point 2 → ℝ) (z q : Point 2) :=
  singular (chord z q) * |b q - b z|

variable {b : Point 2 → ℝ} {B : ℝ}

private theorem continuous_term (hb : ContDiff ℝ 1 b) (hB : ∀ q, |b q| ≤ B) (z : Point 2) :
    Integrable (term b z) area ∧ ContinuousAt (fun y => ∫ q, term b y q ∂area) z := by
  obtain ⟨C, hC, hh⟩ := local_chord hb hB z
  let g (d : ℝ) := C * d ^ (-(9 / 8) : ℝ)
  have h₀ : Integrable (fun q => g (chord 0 q)) area :=
    (power_integrable (by norm_num : (9 / 8 : ℝ) ∈ Ioo 0 (3 / 2))).const_mul C
  have hm (y : Point 2) : Measurable (term b y) :=
    ((measurable_pole y).pow_const (-(13 / 8) : ℝ)).mul (hb.continuous.measurable.sub_const _).abs
  have he : ∀ᶠ y in 𝓝 z, ∀ q, term b y q ∈ Icc (0 : ℝ) (g (chord y q)) := by
    filter_upwards [hh] with y hy q
    refine ⟨mul_nonneg (singular_nonneg _ _) (abs_nonneg _), ?_⟩
    refine (mul_le_mul_of_nonneg_left (hy q) (singular_nonneg y q)).trans_eq ?_
    dsimp only [g]
    rw [mul_left_comm, singular, Real.sqrt_eq_rpow]
    by_cases h : y = q
    · norm_num [h, chord_self, Real.zero_rpow]
    rw [← Real.rpow_add (chord_positive h)]
    norm_num
  have hi (y : Point 2) := integrable_centered (f := g) h₀ y
  refine ⟨(hi z).mono' (hm z).aestronglyMeasurable (.of_forall fun q => ?_),
    transport_tendsto hm (g := fun y q => g (chord y q)) ?_ hi ?_ he ?_ ?_⟩
  · rw [Real.norm_of_nonneg (he.self_of_nhds q).1]
    exact (he.self_of_nhds q).2
  · intro y
    exact measurable_const.mul ((measurable_pole y).pow_const _)
  · intro y
    rw [centered y g, centered z g]
  · filter_upwards [area.ae_ne z] with q hq
    simp only [term, singular, chord_comm _ q]
    exact ((smooth_chord q).continuous.continuousAt.rpow_const
      (.inl (chord_positive hq).ne')).mul (continuousAt_const.sub hb.continuous.continuousAt).abs
  · filter_upwards [area.ae_ne z] with q hq
    simp only [g, chord_comm _ q]
    exact continuousAt_const.mul ((smooth_chord q).continuous.continuousAt.rpow_const
      (.inl (chord_positive hq).ne'))

private theorem oscillation_term (h₀ : b 0 = 0) (z : Point 2) :
    oscillation z b = fun q => term b 0 q + term b z q := by
  simp [oscillation, term, h₀, funext_iff]

theorem oscillation_integrable (hb : ContDiff ℝ 1 b) (hB : ∀ q, |b q| ≤ B) (h₀ : b 0 = 0)
    (z : Point 2) : Integrable (oscillation z b) area := by
  rw [oscillation_term h₀]
  exact (continuous_term hb hB 0).1.add (continuous_term hb hB z).1

theorem continuous_cost (hb : ContDiff ℝ 1 b) (hB : ∀ q, |b q| ≤ B) (h₀ : b 0 = 0) :
    Continuous (fun z => cost z b) := by
  have hi (z : Point 2) := (continuous_term hb hB z).1
  simp only [cost, oscillation_term h₀, integral_add (hi 0) (hi _)]
  exact hb.continuous.abs.add
    (continuous_const.add (continuous_iff_continuousAt.mpr fun z => (continuous_term hb hB z).2))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
