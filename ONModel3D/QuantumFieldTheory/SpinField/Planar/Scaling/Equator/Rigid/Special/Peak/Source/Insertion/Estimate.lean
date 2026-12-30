module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Separation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass the separated density and one plateau price to a uniform
bound for every smooth test vanishing at the fixed insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Cap
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

namespace Chart

structure Estimate (H : Chart) (ε C : ℝ) : Prop where
  mass : |H.value (plateau ε)| ≤ density 3 H.center * C
  body : ∀ᵐ q ∂volume, |H.kernel q| ≤ density 3 H.center * C * density 3 q *
    (singular (chord 0 q) + singular (chord H.center q))

variable {H : Chart} {ε C : ℝ} {b : Point 2 → ℝ}

theorem Estimate.contact (he : H.Estimate ε C)
    (hr : H.Regular) (hε : 0 < ε) (hC : 0 ≤ C) (hz : ε ≤ chord 0 H.center)
    (hb : ContDiff ℝ 1 b) (hB : ∃ B, ∀ q, |b q| ≤ B) (h₀ : b 0 = 0) :
    |H.value b| ≤ density 3 H.center * (C * loss ε * cost H.center b) := by
  obtain ⟨B, hB⟩ := hB
  have hi := integrable_area.mp (oscillation_integrable hb hB h₀ H.center)
  have ha := density_pos 3 H.center
  have hu := loss_one hε
  have h₁ : |b H.center * H.value (plateau ε)| ≤
      density 3 H.center * C * loss ε * |b H.center| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (he.mass.trans (le_mul_of_one_le_right (mul_nonneg ha.le hC) hu)) (abs_nonneg _)
  have h₂ : |∫ q, (b q - b H.center * plateau ε q) * H.kernel q| ≤
      density 3 H.center * C * loss ε * (∫ q, oscillation H.center b q ∂area) := by
    rw [← Real.norm_eq_abs, integral_area, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
    filter_upwards [he.body, volume.ae_ne 0, volume.ae_ne H.center] with q hq hq₀ hqz
    rw [Real.norm_eq_abs]
    have hm := mul_nonneg (mul_nonneg ha.le hC) (density_pos 3 q).le
    exact (separation_bound hε hz hm hq₀ hqz hq b).trans_eq (by ring)
  rw [hr.subtract hb.continuous (plateau_smooth ε).continuous h₀ (plateau_first hε)
    (plateau_second hε ((half_lt_self hε).le.trans hz))]
  exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by unfold cost; ring)

end Chart


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
