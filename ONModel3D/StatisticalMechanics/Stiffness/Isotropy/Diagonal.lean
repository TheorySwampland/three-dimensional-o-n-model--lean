module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Moment

/-! Isotropy on the three coordinate planes. The diagonal mirror compares the
two equivalent axes of the plane with its diagonal. This saturates the bound
at one momentum and hence along every line perpendicular to an axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter
open scoped Topology

namespace IsCurrentLimit

variable {M : Momentum → Fin 3 → Fin 3 → ℝ} {ρ : ℝ} (h : IsCurrentLimit M ρ)

include h

theorem second_eq (x y z : ℝ) : M ![x, y, z] 1 1 = M ![y, x, z] 0 0 := by
  simpa using h.swap01 x y z 0 0

/-- Conservation for the profile across the diagonal plane. -/
theorem flux_moment (a b ω : ℝ) : ω^2 * flux M ![a + ω, a - ω, b] =
    a^2 * (M ![a + ω, a - ω, b] 0 0 + 2 * M ![a + ω, a - ω, b] 0 1 +
      M ![a + ω, a - ω, b] 1 1) +
    2 * a * b * (M ![a + ω, a - ω, b] 0 2 + M ![a + ω, a - ω, b] 1 2) +
    b^2 * M ![a + ω, a - ω, b] 2 2 := by
  have h₀ := h.closed_vec (a + ω) (a - ω) b 0
  have h₁ := h.closed_vec (a + ω) (a - ω) b 1
  have h₂ := h.closed_vec (a + ω) (a - ω) b 2
  rw [h.symm _ 1 0, h.symm _ 2 0] at h₀
  rw [h.symm _ 2 1] at h₁
  unfold flux
  linear_combination ω * (h₀ - h₁) - a * (h₀ + h₁) - b * h₂

private theorem plane_sum {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 ≤ M ![x, y, 0] 0 0 + 2 * M ![x, y, 0] 0 1 + M ![x, y, 0] 1 1 ∧
      M ![x, y, 0] 0 0 + 2 * M ![x, y, 0] 0 1 + M ![x, y, 0] 1 1 ≤ 2 * ρ := by
  have h₀ := h.closed_vec x y 0 0
  have h₁ := h.closed_vec x y 0 1
  rw [h.symm _ 1 0] at h₀
  have hs : (M ![x, y, 0] 0 0 + 2 * M ![x, y, 0] 0 1 + M ![x, y, 0] 1 1) * y^2 =
      M ![x, y, 0] 0 0 * (y - x)^2 := by
    linear_combination (2 * y - x) * h₀ + y * h₁
  have hn := h.nonneg (p := y) (q := 0) (.inl hy) x
  have hu := h.upper (p := y) (q := 0) (.inl hy) x
  have hy2 : 0 < y^2 := by positivity
  constructor
  · exact le_of_mul_le_mul_right (by rw [zero_mul, hs]; positivity) hy2
  · refine le_of_mul_le_mul_right (a := y^2 * (x^2 + y^2)) ?_ (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hu (sq_nonneg (y - x))
    have h₃ := mul_nonneg (mul_nonneg h.level_nonneg hy2.le) (sq_nonneg (x + y))
    linear_combination h₂ + h₃ + (x^2 + y^2) * hs

private theorem plane_flux {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ω : ℝ in atTop, 0 ≤ ω^2 * flux M ![a + ω, a - ω, 0] ∧
      ω^2 * flux M ![a + ω, a - ω, 0] ≤ 2 * ρ * a^2 := by
  filter_upwards [eventually_gt_atTop a] with ω hω
  obtain ⟨h₀, h₁⟩ := h.plane_sum (x := a + ω) (y := a - ω) (by linarith) (by linarith)
  rw [h.flux_moment]
  constructor
  · linear_combination mul_nonneg (sq_nonneg a) h₀
  · linear_combination mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)

private theorem plane_flux_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ω => flux M ![a + ω, a - ω, 0]) atTop (𝓝 0) := by
  have hi : Tendsto (fun ω : ℝ => 2 * ρ * a^2 * (ω^2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_mul (2 * ρ * a^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [h.plane_flux ha, eventually_gt_atTop 0] with ω hω h₀
    exact nonneg_of_mul_nonneg_right hω.1 (by positivity)
  · filter_upwards [h.plane_flux ha, eventually_gt_atTop 0] with ω hω h₀
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hω.2

private theorem plane_corner (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) :
    M ![a, a, 0] 0 0 * (a^2 + a^2 + 0^2) = ρ * (a^2 + 0^2) := by
  refine le_antisymm (h.upper (.inl ha.ne') a) ?_
  have hg := (h.diagonal a 0 (.inl ha.ne')).gap (T := 2 * ρ * a^2) (h.plane_flux_zero ha)
    (fun ε hε => (h.plane_flux ha).mono fun ω hω => hω.2.trans (by linarith)) le_rfl ha.le
  simp only [add_zero, sub_zero, sub_self] at hg
  have e₀ : flux M ![a, a, 0] = 4 * M ![a, a, 0] 0 0 := by
    have hc := h.closed_vec a a 0 0
    rw [h.symm _ 1 0] at hc
    have hs : M ![a, a, 0] 0 1 = -M ![a, a, 0] 0 0 := by
      refine mul_left_cancel₀ ha.ne' ?_
      linear_combination hc
    rw [flux, h.second_eq, hs]
    ring
  have e₁ : flux M ![a + a, 0, 0] = ρ := by
    have hc := h.closed_vec (a + a) 0 0 0
    have hz : M ![a + a, 0, 0] 0 0 = 0 := by
      refine mul_left_cancel₀ (by positivity : a + a ≠ 0) ?_
      linear_combination hc
    rw [flux, hz, h.normal1 (.inl (by positivity)), (h.zero1 _ _).1]
    ring
  rw [e₀, e₁] at hg
  have hp : 0 < a^2 * ρ := by positivity
  refine le_of_mul_le_mul_left ?_ hρ
  linear_combination hg / 2

/-- Isotropy for momenta in a coordinate plane. -/
theorem plane (hρ : 0 < ρ) (x y : ℝ) : M ![x, y, 0] 0 0 * (x^2 + y^2) = ρ * y^2 := by
  by_cases hy : y = 0
  · subst y
    have hc := h.closed_vec x 0 0 0
    linear_combination x * hc
  have hp := abs_pos.mpr hy
  have hs := h.saturate hρ (.inl hp.ne') hp (h.plane_corner hρ hp) x
  have he : M ![x, |y|, 0] 0 0 = M ![x, y, 0] 0 0 := by
    rcases abs_choice y with hy | hy <;> simp only [hy, h.even1]
  rw [he, sq_abs] at hs
  linear_combination hs

end IsCurrentLimit

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
