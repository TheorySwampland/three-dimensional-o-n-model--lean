module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Corner

/-! Coordinate and diagonal reflection positivity, conservation, cubic
symmetry and the constant value on a tangential diagonal determine a scaling
limit of the current symbol: it is a multiple of the transverse projector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter
open scoped Topology

/-- The projector perpendicular to a nonzero momentum. -/
def transverse (k : Momentum) (i j : Fin 3) : ℝ :=
  (if i = j then 1 else 0) - k i * k j / momentumSq k

namespace IsCurrentLimit

variable {M : Momentum → Fin 3 → Fin 3 → ℝ} {ρ : ℝ} (h : IsCurrentLimit M ρ)

include h

theorem flip_flux (x y z : ℝ) :
    flux M ![x, -y, z] = M ![x, y, z] 0 0 + M ![x, y, z] 1 1 + 2 * M ![x, y, z] 0 1 := by
  have h₀ := h.flip1 x y z 0 0
  have h₁ := h.flip1 x y z 1 1
  have h₂ := h.flip1 x y z 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁ h₂
  rw [flux, h₀, h₁, h₂]
  ring

private theorem off_zero (h₀ : ρ = 0) (x y z : ℝ) : M ![x, y, z] 0 1 = 0 := by
  by_cases hx : x = 0
  · subst x
    have := h.flip0 0 y z 0 1
    simp only [neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  by_cases hy : y = 0
  · subst y
    exact (h.zero1 x z).1
  have hd (x y z : ℝ) (hy : y ≠ 0) : M ![x, y, z] 0 0 = 0 := by
    refine le_antisymm (le_of_mul_le_mul_right ?_ (by positivity : 0 < x^2 + y^2 + z^2))
      (h.nonneg (.inl hy) x)
    simpa [h₀] using h.upper (.inl hy) x
  have h₂₂ : M ![x, y, z] 2 2 = M ![z, y, x] 0 0 := by
    simpa using h.swap02 x y z 0 0
  have hc₀ := h.closed_vec x y z 0
  have hc₁ := h.closed_vec x y z 1
  have hc₂ := h.closed_vec x y z 2
  rw [h.symm _ 1 0, h.symm _ 2 0, hd x y z hy] at hc₀
  rw [h.symm _ 2 1, h.second_eq, hd y x z hx] at hc₁
  rw [h₂₂, hd z y x hy] at hc₂
  refine mul_left_cancel₀ (mul_ne_zero hx hy) ?_
  linear_combination (x * hc₀ + y * hc₁ - z * hc₂) / 2

private theorem off_generic {x y : ℝ} (hp : x + y ≠ 0) (hm : x - y ≠ 0) (z : ℝ) :
    M ![x, y, z] 0 1 * (x^2 + y^2 + z^2) = -(ρ * (x * y)) := by
  rcases h.level_nonneg.eq_or_lt with h₀ | hρ
  · rw [h.off_zero h₀.symm]
    simp [← h₀]
  · have h₁ := h.flux_eq hρ hp z
    have h₂ := h.flux_eq hρ (x := x) (y := -y) (by rwa [← sub_eq_add_neg]) z
    rw [h.flip_flux] at h₂
    rw [flux] at h₁
    linear_combination (h₂ - h₁) / 4

theorem off_diagonal (x y z : ℝ) :
    M ![x, y, z] 0 1 * (x^2 + y^2 + z^2) = -(ρ * (x * y)) := by
  by_cases hx : x = 0
  · subst x
    have := h.flip0 0 y z 0 1
    simp only [neg_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linear_combination (y^2 + z^2) / 2 * this
  have hk : (![x, y, z] : Momentum) ≠ 0 := fun he => hx (congrFun he 0)
  have ht := (h.tendsto_near hk ![1, 0, 0] 0 1).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hl : Tendsto (fun s : ℝ => M ![x + s, y, z] 0 1 * ((x + s)^2 + y^2 + z^2)) (𝓝[≠] 0)
      (𝓝 (M ![x, y, z] 0 1 * (x^2 + y^2 + z^2))) := by
    refine Tendsto.mul (ht.congr fun s => ?_) ?_
    · congr 1
      funext i
      fin_cases i <;> simp
    · have : Continuous fun s : ℝ => (x + s)^2 + y^2 + z^2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun s : ℝ => -(ρ * ((x + s) * y))) (𝓝[≠] 0) (𝓝 (-(ρ * (x * y)))) := by
    have : Continuous fun s : ℝ => -(ρ * ((x + s) * y)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hl.congr' ?_) hr
  have hne (c : ℝ) : ∀ᶠ s : ℝ in 𝓝[≠] 0, x + s + c ≠ 0 := by
    by_cases hc : x + c = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs he
      exact hs (Set.mem_singleton_iff.mpr (by linear_combination he - hc))
    · have : Continuous fun s : ℝ => x + s + c := by fun_prop
      exact ((this.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_ne (by simpa using hc)
  filter_upwards [hne y, hne (-y)] with s h₁ h₂
  exact h.off_generic h₁ (by rwa [sub_eq_add_neg]) z

/-- The scaling limit is a multiple of the transverse projector. -/
theorem isotropic {k : Momentum} (hk : k ≠ 0) (i j : Fin 3) :
    M k i j = ρ * transverse k i j := by
  have hs := momentumSq_pos hk
  have ho (x y z : ℝ) : M ![x, y, z] 0 2 * (x^2 + y^2 + z^2) = -(ρ * (x * z)) := by
    have := h.swap12 x y z 0 1
    rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 from rfl, Equiv.swap_apply_left] at this
    rw [this]
    linear_combination h.off_diagonal x z y
  have hd (x y z : ℝ) (hn : (![x, y, z] : Momentum) ≠ 0) :
      M ![x, y, z] 0 0 * (x^2 + y^2 + z^2) = ρ * (y^2 + z^2) := by
    by_cases hx : x = 0
    · subst x
      have hyz : y ≠ 0 ∨ z ≠ 0 := by
        by_contra! hc
        apply hn
        rw [hc.1, hc.2]
        funext i
        fin_cases i <;> rfl
      rw [h.normal hyz]
      ring
    have hc := h.closed_vec x y z 0
    rw [h.symm _ 1 0, h.symm _ 2 0] at hc
    refine mul_left_cancel₀ hx ?_
    linear_combination (x^2 + y^2 + z^2) * hc - y * h.off_diagonal x y z - z * ho x y z
  have he : M k 0 0 * momentumSq k = ρ * (momentumSq k - k 0 * k 0) ∧
      M k 1 1 * momentumSq k = ρ * (momentumSq k - k 1 * k 1) ∧
      M k 2 2 * momentumSq k = ρ * (momentumSq k - k 2 * k 2) ∧
      M k 0 1 * momentumSq k = -(ρ * (k 0 * k 1)) ∧
      M k 0 2 * momentumSq k = -(ρ * (k 0 * k 2)) ∧
      M k 1 2 * momentumSq k = -(ρ * (k 1 * k 2)) := by
    obtain ⟨x, y, z, rfl⟩ : ∃ x y z : ℝ, k = ![x, y, z] := ⟨_, _, _, momentum_eta k⟩
    have hn₁ : (![y, x, z] : Momentum) ≠ 0 := by
      intro hz
      apply hk
      funext i
      fin_cases i
      exacts [congrFun hz 1, congrFun hz 0, congrFun hz 2]
    have hn₂ : (![z, y, x] : Momentum) ≠ 0 := by
      intro hz
      apply hk
      funext i
      fin_cases i
      exacts [congrFun hz 2, congrFun hz 1, congrFun hz 0]
    have h₂₂ : M ![x, y, z] 2 2 = M ![z, y, x] 0 0 := by
      simpa using h.swap02 x y z 0 0
    have h₁₂ : M ![x, y, z] 1 2 = M ![y, x, z] 0 2 := by
      simpa [show Equiv.swap (0 : Fin 3) 1 2 = 2 from rfl] using h.swap01 x y z 0 2
    rw [momentumSq_vec, h.second_eq, h₂₂, h₁₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination hd x y z hk
    · linear_combination hd y x z hn₁
    · linear_combination hd z y x hn₂
    · linear_combination h.off_diagonal x y z
    · linear_combination ho x y z
    · linear_combination ho y x z
  have hf (a b c : ℝ) (hab : a * momentumSq k = ρ * (momentumSq k * c - b)) :
      a = ρ * (c - b / momentumSq k) := by
    refine mul_right_cancel₀ hs.ne' (hab.trans ?_)
    field_simp
  obtain ⟨h₀₀, h₁₁, h₂₂, h₀₁, h₀₂, h₁₂⟩ := he
  unfold transverse
  fin_cases i <;> fin_cases j <;> refine hf _ _ _ ?_ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
      h.symm _ 1 0, h.symm _ 2 0, h.symm _ 2 1]
  · linear_combination h₀₀
  · linear_combination h₀₁
  · linear_combination h₀₂
  · linear_combination h₀₁
  · linear_combination h₁₁
  · linear_combination h₁₂
  · linear_combination h₀₂
  · linear_combination h₁₂
  · linear_combination h₂₂

end IsCurrentLimit

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
