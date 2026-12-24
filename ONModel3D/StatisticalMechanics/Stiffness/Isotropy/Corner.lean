module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Diagonal

/-! The profile across a diagonal mirror is a massless propagator for every
transverse momentum. Threefold symmetry on the body diagonal supplies the
remaining saturated value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter
open scoped Topology

namespace IsCurrentLimit

variable {M : Momentum → Fin 3 → Fin 3 → ℝ} {ρ : ℝ} (h : IsCurrentLimit M ρ)

include h

private theorem flux_limit (hρ : 0 < ρ) (a b : ℝ) :
    Tendsto (fun ω => ω^2 * flux M ![a + ω, a - ω, b]) atTop (𝓝 (ρ * (2 * a^2 + b^2))) := by
  have hn : (![1, -1, 0] : Momentum) ≠ 0 := fun he => one_ne_zero (congrFun he 0)
  have hf (i j : Fin 3) (c : ℝ) (hc : ∀ ω : ℝ, 0 < ω → M ![ω, -ω, 0] i j = c) :
      Tendsto (fun ω => M ![a + ω, a - ω, b] i j) atTop (𝓝 c) := by
    have := (h.tendsto_far hn ![a, a, b] i j).add_const c
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ω hω
    have e₁ : ω • (![1, -1, 0] : Momentum) = ![ω, -ω, 0] := by
      funext i
      fin_cases i <;> simp
    have e₂ : (![ω, -ω, 0] : Momentum) + ![a, a, b] = ![a + ω, a - ω, b] := by
      funext i
      fin_cases i <;> simp <;> ring
    rw [e₁, e₂, hc ω hω, sub_add_cancel]
  have v₀ (ω : ℝ) (hω : 0 < ω) : M ![ω, -ω, 0] 0 0 = ρ / 2 := by
    refine mul_right_cancel₀ (by positivity : ω^2 + ω^2 ≠ 0) ?_
    linear_combination h.plane hρ ω (-ω)
  have v₁ (ω : ℝ) (hω : 0 < ω) : M ![ω, -ω, 0] 1 1 = ρ / 2 := by
    rw [h.second_eq]
    refine mul_right_cancel₀ (by positivity : ω^2 + ω^2 ≠ 0) ?_
    linear_combination h.plane hρ (-ω) ω
  have v₂ (ω : ℝ) (hω : 0 < ω) : M ![ω, -ω, 0] 0 1 = ρ / 2 := by
    have hc := h.closed_vec ω (-ω) 0 0
    rw [h.symm _ 1 0, v₀ ω hω] at hc
    refine mul_left_cancel₀ hω.ne' ?_
    linear_combination -hc
  have h₀ := hf 0 0 _ v₀
  have h₁ := hf 1 1 _ v₁
  have h₂ := hf 0 1 _ v₂
  have h₃ := hf 0 2 0 fun ω _ => (h.zero2 ω (-ω)).1
  have h₄ := hf 1 2 0 fun ω _ => (h.zero2 ω (-ω)).2
  have h₅ := hf 2 2 ρ fun ω hω => h.normal2 (.inl hω.ne')
  have := ((((h₀.add (h₂.const_mul 2)).add h₁).const_mul (a^2)).add
    ((h₃.add h₄).const_mul (2 * a * b))).add (h₅.const_mul (b^2))
  rw [show a^2 * (ρ / 2 + 2 * (ρ / 2) + ρ / 2) + 2 * a * b * (0 + 0) + b^2 * ρ =
    ρ * (2 * a^2 + b^2) by ring] at this
  exact this.congr fun ω => (h.flux_moment a b ω).symm

private theorem flux_edge (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    flux M ![a + a, a - a, b] * (4 * a^2 + b^2) = 2 * ρ * (2 * a^2 + b^2) := by
  rw [sub_self]
  have hp := h.plane hρ (a + a) b
  rw [h.swap_normal] at hp
  rw [flux, h.normal1 (.inl (by positivity)), (h.zero1 _ _).1]
  linear_combination hp

private theorem flux_lower (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    2 * ρ ≤ flux M ![a, a, b] := by
  have ht := h.flux_limit hρ a b
  have hg := (h.diagonal a b (.inl ha.ne')).gap (tendsto_zero_of_sq ht) (eventually_sq_le ht)
    le_rfl ha.le
  simp only [add_zero, sub_zero] at hg
  have he := h.flux_edge hρ ha b
  refine le_of_mul_le_mul_left (a := ρ * (2 * a^2 + b^2)^2) ?_ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 4 * a^2 + b^2)
  linear_combination h₁ - (a^2 * flux M ![a, a, b] + ρ * (2 * a^2 + b^2)) * he

private theorem corner (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    M ![ω, a, a] 0 0 * (ω^2 + a^2 + a^2) = ρ * (a^2 + a^2) := by
  refine h.saturate hρ (.inl ha.ne') ha (le_antisymm (h.upper (.inl ha.ne') a) ?_) ω
  have hc := h.closed_vec a a a 0
  have hs : M ![a, a, a] 0 2 = M ![a, a, a] 0 1 := by
    simpa [show Equiv.swap (1 : Fin 3) 2 0 = 0 from rfl] using h.swap12 a a a 0 1
  rw [h.symm _ 1 0, h.symm _ 2 0, hs] at hc
  have hl := h.flux_lower hρ ha a
  rw [flux, h.second_eq] at hl
  linear_combination a^2 * hl - a * hc

private theorem flux_center (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    flux M ![a, a, b] = 2 * ρ := by
  refine le_antisymm ?_ (h.flux_lower hρ ha b)
  have h₂₂ : M ![a, a, b] 2 2 = M ![b, a, a] 0 0 := by
    simpa using h.swap02 a a b 0 0
  have h₁₂ : M ![a, a, b] 1 2 = M ![a, a, b] 0 2 := by
    simpa [show Equiv.swap (0 : Fin 3) 1 2 = 2 from rfl] using h.swap01 a a b 0 2
  have hc₀ := h.closed_vec a a b 0
  have hc₂ := h.closed_vec a a b 2
  rw [h.symm _ 1 0, h.symm _ 2 0] at hc₀
  rw [h₁₂, h₂₂] at hc₂
  have hu := h.upper (p := a) (q := b) (.inl ha.ne') a
  have hv := h.corner hρ ha b
  refine le_of_mul_le_mul_left (a := 2 * a^2 * (2 * a^2 + b^2)) ?_ (by positivity)
  rw [flux, h.second_eq]
  linear_combination 8 * a^2 * hu - 4 * a * (2 * a^2 + b^2) * hc₀ +
    2 * b * (2 * a^2 + b^2) * hc₂ - 2 * b^2 * hv

private theorem flux_pos (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) (b : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    flux M ![a + ω, a - ω, b] * (2 * ω^2 + 2 * a^2 + b^2) = 2 * ρ * (2 * a^2 + b^2) := by
  have ht := h.flux_limit hρ a b
  have h₀ := h.flux_center hρ ha b
  have he := h.flux_edge hρ ha b
  have := (h.diagonal a b (.inl ha.ne')).rigid (tendsto_zero_of_sq ht) (eventually_sq_le ht)
    (by positivity) (by simpa only [add_zero, sub_zero, h₀] using (by positivity : 0 < 2 * ρ)) ha
    (by
      simp only [add_zero, sub_zero, h₀]
      linear_combination ρ * he) hω
  simp only [add_zero, sub_zero, h₀] at this
  refine mul_left_cancel₀ hρ.ne' ?_
  linear_combination this

/-- The exact response across a diagonal plane. -/
theorem flux_eq (hρ : 0 < ρ) {x y : ℝ} (hxy : x + y ≠ 0) (z : ℝ) :
    flux M ![x, y, z] * (x^2 + y^2 + z^2) = ρ * ((x + y)^2 + 2 * z^2) := by
  have hneg (x y z : ℝ) : flux M ![-x, -y, -z] = flux M ![x, y, z] := by
    have hs (i j : Fin 3) : M ![-x, -y, -z] i j = M ![x, y, z] i j := by
      simpa using h.sign (fun _ => -1) (fun _ => .inr rfl) (-x) (-y) (-z) i j
    simp only [flux, hs]
  have hswap (x y z : ℝ) : flux M ![y, x, z] = flux M ![x, y, z] := by
    have h₀₁ : M ![y, x, z] 0 1 = M ![x, y, z] 0 1 := by
      have := h.swap01 x y z 0 1
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, h.symm] at this
      exact this.symm
    rw [flux, flux, h.second_eq, h.second_eq, h₀₁]
    ring
  wlog hle : y ≤ x generalizing x y
  · have := this (x := y) (y := x) (by rwa [add_comm]) (le_of_not_ge hle)
    rw [hswap] at this
    linear_combination this
  rcases hxy.lt_or_gt with hs | hs
  · have := h.flux_pos hρ (a := (-x - y) / 2) (by linarith) (-z) (ω := (x - y) / 2) (by linarith)
    have hv : (![(-x - y) / 2 + (x - y) / 2, (-x - y) / 2 - (x - y) / 2, -z] : Momentum) =
        ![-y, -x, -z] := by
      congr 1 <;> ring_nf
    rw [hv, hneg, hswap] at this
    linear_combination this
  · have := h.flux_pos hρ (a := (x + y) / 2) (by linarith) z (ω := (x - y) / 2) (by linarith)
    have hv : (![(x + y) / 2 + (x - y) / 2, (x + y) / 2 - (x - y) / 2, z] : Momentum) =
        ![x, y, z] := by
      congr 1 <;> ring_nf
    rw [hv] at this
    linear_combination this

end IsCurrentLimit

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
