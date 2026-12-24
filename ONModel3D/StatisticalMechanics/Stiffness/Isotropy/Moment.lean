module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Plane

/-! The massless propagator bounds each diagonal component of the limit.
Conservation fixes the second moment of the profile across a coordinate
plane, and equality at one positive frequency gives equality everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter
open scoped Topology

theorem tendsto_zero_of_sq {g : ℝ → ℝ} {T : ℝ}
    (h : Tendsto (fun ω => ω^2 * g ω) atTop (𝓝 T)) : Tendsto g atTop (𝓝 0) := by
  have hi : Tendsto (fun ω : ℝ => (ω^2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
  have := h.mul hi
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ω hω
  field_simp

theorem eventually_sq_le {g : ℝ → ℝ} {T : ℝ}
    (h : Tendsto (fun ω => ω^2 * g ω) atTop (𝓝 T)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ ω in atTop, ω^2 * g ω ≤ T + ε :=
  (h.eventually (gt_mem_nhds (lt_add_of_pos_right T hε))).mono fun _ => le_of_lt

namespace IsCurrentLimit

variable {M : Momentum → Fin 3 → Fin 3 → ℝ} {ρ : ℝ} (h : IsCurrentLimit M ρ)

include h

/-- Conservation expresses the normal profile through the tangential block. -/
theorem second_moment (ω p q : ℝ) : ω^2 * M ![ω, p, q] 0 0 =
    p^2 * M ![ω, p, q] 1 1 + 2 * p * q * M ![ω, p, q] 1 2 + q^2 * M ![ω, p, q] 2 2 := by
  have h₀ := h.closed_vec ω p q 0
  have h₁ := h.closed_vec ω p q 1
  have h₂ := h.closed_vec ω p q 2
  rw [h.symm _ 1 0, h.symm _ 2 0] at h₀
  rw [h.symm _ 2 1] at h₁
  linear_combination ω * h₀ - p * h₁ - q * h₂

theorem axis_moment (p q : ℝ) : Tendsto (fun ω => ω^2 * M ![ω, p, q] 0 0) atTop
    (𝓝 (ρ * (p^2 + q^2))) := by
  have hn : (![1, 0, 0] : Momentum) ≠ 0 := fun he => one_ne_zero (congrFun he 0)
  have hf (i j : Fin 3) (c : ℝ) (hc : ∀ ω : ℝ, 0 < ω → M ![ω, 0, 0] i j = c) :
      Tendsto (fun ω => M ![ω, p, q] i j) atTop (𝓝 c) := by
    have := (h.tendsto_far hn ![0, p, q] i j).add_const c
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ω hω
    have e₁ : ω • (![1, 0, 0] : Momentum) = ![ω, 0, 0] := by
      funext i
      fin_cases i <;> simp
    have e₂ : (![ω, 0, 0] : Momentum) + ![0, p, q] = ![ω, p, q] := by
      funext i
      fin_cases i <;> simp
    rw [e₁, e₂, hc ω hω, sub_add_cancel]
  have h₁ := hf 1 1 ρ fun ω hω => h.normal1 (.inl hω.ne')
  have h₂ := hf 1 2 0 fun ω _ => (h.zero1 ω 0).2
  have h₃ := hf 2 2 ρ fun ω hω => h.normal2 (.inl hω.ne')
  have := ((h₁.const_mul (p^2)).add (h₂.const_mul (2 * p * q))).add (h₃.const_mul (q^2))
  rw [show p^2 * ρ + 2 * p * q * 0 + q^2 * ρ = ρ * (p^2 + q^2) by ring] at this
  exact this.congr fun ω => (h.second_moment ω p q).symm

theorem nonneg {p q : ℝ} (hn : p ≠ 0 ∨ q ≠ 0) (ω : ℝ) : 0 ≤ M ![ω, p, q] 0 0 := by
  have := (h.axis p q hn).nonneg (tendsto_zero_of_sq (h.axis_moment p q)) (abs_nonneg ω)
  rcases abs_choice ω with hω | hω
  · simpa only [hω] using this
  · simpa only [hω, h.even] using this

theorem level_nonneg : 0 ≤ ρ := by
  have := h.nonneg (p := 1) (q := 0) (.inl one_ne_zero) 0
  rwa [h.normal (.inl one_ne_zero)] at this

private theorem gap {p q : ℝ} (hn : p ≠ 0 ∨ q ≠ 0) (ω : ℝ) :
    ω^2 * (ρ * M ![ω, p, q] 0 0) ≤ ρ * (p^2 + q^2) * (ρ - M ![ω, p, q] 0 0) := by
  have ht := h.axis_moment p q
  have := (h.axis p q hn).gap (tendsto_zero_of_sq ht) (eventually_sq_le ht) le_rfl (abs_nonneg ω)
  have he : M ![|ω|, p, q] 0 0 = M ![ω, p, q] 0 0 := by
    rcases abs_choice ω with hω | hω <;> simp only [hω, h.even]
  simp only [he, h.normal hn, sq_abs] at this
  linear_combination this

/-- The massless propagator bounds each diagonal component. -/
theorem upper {p q : ℝ} (hn : p ≠ 0 ∨ q ≠ 0) (ω : ℝ) :
    M ![ω, p, q] 0 0 * (ω^2 + p^2 + q^2) ≤ ρ * (p^2 + q^2) := by
  rcases h.level_nonneg.eq_or_lt with h₀ | h₀
  · have h₁ : M ![|ω|, p, q] 0 0 ≤ ρ := by
      rcases (abs_nonneg ω).eq_or_lt with hω | hω
      · rw [← hω, h.normal hn]
      · exact ((h.axis p q hn).anti 0 |ω| le_rfl hω).trans_eq (h.normal hn)
    have he : M ![|ω|, p, q] 0 0 = M ![ω, p, q] 0 0 := by
      rcases abs_choice ω with hω | hω <;> simp only [hω, h.even]
    rw [he, ← h₀] at h₁
    rw [le_antisymm h₁ (h.nonneg hn ω), ← h₀, zero_mul, zero_mul]
  · refine le_of_mul_le_mul_left ?_ h₀
    linear_combination h.gap hn ω

/-- One saturated positive frequency determines the profile. -/
theorem saturate (hρ : 0 < ρ) {p q x : ℝ} (hn : p ≠ 0 ∨ q ≠ 0) (hx : 0 < x)
    (he : M ![x, p, q] 0 0 * (x^2 + p^2 + q^2) = ρ * (p^2 + q^2)) (ω : ℝ) :
    M ![ω, p, q] 0 0 * (ω^2 + p^2 + q^2) = ρ * (p^2 + q^2) := by
  have hs : 0 < p^2 + q^2 := by
    rcases hn with hp | hq
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hq)
  have ht := h.axis_moment p q
  have h₀ := h.normal hn
  have := (h.axis p q hn).rigid (tendsto_zero_of_sq ht) (eventually_sq_le ht) (mul_pos hρ hs)
    (by rw [h₀]; exact hρ) hx (by rw [h₀]; linear_combination ρ * he) (abs_nonneg ω)
  have hω : M ![|ω|, p, q] 0 0 = M ![ω, p, q] 0 0 := by
    rcases abs_choice ω with hω | hω <;> simp only [hω, h.even]
  simp only [hω, h₀, sq_abs] at this
  refine mul_left_cancel₀ hρ.ne' ?_
  linear_combination this

end IsCurrentLimit

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
