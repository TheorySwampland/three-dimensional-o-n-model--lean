module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Geometry.Window

/-! Convert the three distance bounds on the patch into bounds in
the Euclidean two-point unit. The factor sixteen includes the ratio
between the supremum norm and the Euclidean radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open QFTInfra.Foundation
open Critical.Interaction (radius)
open Collision.Ring (factor factor_pos factor_antitone radius_le_two_norm)

variable {Δ a r : ℝ} {x y v w : Point 2} {u α : ℝ}

theorem factor_scaled (_hΔ : 1/2 < Δ) (hu : Δ ≤ 3/4) (ha : 0 < a) (ha' : a ≤ 1) (hr : 0 < r) :
    factor Δ (a * r) ≤ a⁻¹ ^ 2 * factor Δ r := by
  rw [Ring.factor_mul Δ ha hr]
  refine mul_le_mul_of_nonneg_right ?_ (factor_pos Δ hr).le
  have he : a ^ (-2 : ℝ) = a⁻¹ ^ 2 := by rw [Real.rpow_neg ha.le, Real.rpow_two, inv_pow]
  exact (Real.rpow_le_rpow_of_exponent_ge ha ha'
    (by linarith only [hu] : -2 ≤ -2 * Δ)).trans_eq he

theorem Setting.scaled (h : Setting y v u α) (hΔ : 1/2 < Δ) (hu : Δ ≤ 3/4) :
    factor Δ (α * u) ≤ α⁻¹ ^ 2 * factor Δ u :=
  factor_scaled hΔ hu h.radius (h.thin.trans (by norm_num)) h.pos

theorem kernel_bounds (hΔ : 1/2 < Δ) (hu : Δ ≤ 3/4) (hr : 0 < r)
    (hd : r / 2 ≤ dist x y ∧ dist x y ≤ 2 * r) :
    factor Δ r / 16 ≤ powerKernel Δ x y ∧ powerKernel Δ x y ≤ 16 * factor Δ r := by
  rw [dist_eq_norm] at hd
  have h₁ := hd.1.trans (norm_le_radius (x-y))
  have h₂ := radius_le_two_norm (x-y)
  have hp : 0 < radius (x-y) := (half_pos hr).trans_le h₁
  have hΔ' : 0 < Δ := by linarith only [hΔ]
  have hq {R : ℝ} (hR : 0 < R) : factor Δ (1/4 * R) ≤ 16 * factor Δ R := by
    have he := factor_scaled hΔ hu (by norm_num : (0:ℝ) < 1/4) (by norm_num) hR
    norm_num at he
    exact he
  constructor
  · rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 16)]
    refine (factor_antitone hΔ' (by positivity) ?_).trans (hq hp)
    linarith only [hd.2, h₂]
  · exact (factor_antitone hΔ' (by positivity) (by linarith only [h₁, hr])).trans (hq hr)

theorem Setting.bare (h : Setting y v u α) (hΔ : 1/2 < Δ) (hu : Δ ≤ 3/4)
    (hw : w ∈ (patch Δ v u α).region) :
    (0 < powerKernel Δ v w ∧ powerKernel Δ v w ≤ 16 * factor Δ (α * u)) ∧
    (0 < powerKernel Δ 0 w ∧ powerKernel Δ 0 w ≤ 16 * factor Δ u) ∧
    (1/16 ≤ powerKernel Δ w y ∧ powerKernel Δ w y ≤ 16) := by
  have hv := kernel_bounds hΔ hu h.mul_pos (h.dist_v hw)
  have h₀ := kernel_bounds hΔ hu h.pos (x := 0) (y := w) (by
    rw [dist_zero_left]
    exact h.norm_w hw)
  have hy := kernel_bounds hΔ hu zero_lt_one (x := w) (y := y) (by
    rw [mul_one]
    exact h.dist_y hw)
  rw [show factor Δ 1 = 1 from Real.one_rpow _, mul_one] at hy
  exact ⟨⟨(div_pos (factor_pos Δ h.mul_pos) (by norm_num)).trans_le hv.1, hv.2⟩,
    ⟨(div_pos (factor_pos Δ h.pos) (by norm_num)).trans_le h₀.1, h₀.2⟩, hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
