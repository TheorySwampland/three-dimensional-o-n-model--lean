module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dimension

/-! Bound every reflected dyadic covariance by its spectral power. The
zeroth reading absorbs the possibly nonuniform leading coefficient,
and compactness is used only for that fixed separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror

open Filter Critical.Interaction
open scoped Topology

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {H A : Dipole} {E : FieldLaw 2 → ℝ}
  {η Δ α D B e x y : ℝ} {S : ℕ → ℝ}

/-- Only the signed expansion and its absolute remainder mass enter. -/
def Expansion (P : FieldLaw 2) (G : ℝ → ℝ) (E : FieldLaw 2 → ℝ)
    (H A : Dipole) (α D : ℝ) : Prop :=
  ∀ Q ∈ cluster P G, ∀ Δ : ℝ, Scales Q Δ → ∃ x y, Radial Q H A Δ (E Q) α x y D

theorem radial (h : Radial Q H A Δ e α x y D) (hα : 0 < α) (hD : 0 ≤ D)
    (h₀ : covariance Q (fun t => t^(-2*Δ)) H A 1 1 ≤ B) (j : ℕ) :
    covariance Q (fun t => t^(-2*Δ)) H A 1 (2^(j+j)) ≤
      (B+2*D) * (((2:ℝ)^j)^(-e))^2 := by
  have h₁ := (abs_le.mp (h.error 0)).1
  simp only [pow_zero, Real.one_rpow, one_mul] at h₁
  have h₂ := (abs_le.mp (h.error (j+j))).2
  have h₃ : ((2:ℝ)^(j+j))^(-(4*α)) * D ≤ D :=
    mul_le_of_le_one_left hD (Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_pow₀ one_le_two) (by linarith))
  have he : (((2:ℝ)^j)^(-e))^2 = (((2:ℝ)^(j+j))^e)⁻¹ := by
    rw [Real.rpow_neg (by positivity), pow_add, Real.mul_rpow (by positivity) (by positivity),
      sq, mul_inv]
  rw [he, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  linarith only [h₀,h₁,h₂,h₃]

theorem Expansion.uniform (h : Expansion P G E H A α D) (ho : Reheat.Orbit P G η)
    (hs : ∀ Q ∈ cluster P G, ∃ Δ, Scales Q Δ) (hα : 0 < α) (hD : 0 ≤ D) :
    ∃ W ≥ (1 : ℝ), ∀ Q ∈ cluster P G, ∀ Δ : ℝ, Scales Q Δ → ∀ j : ℕ,
      covariance Q (fun t => t^(-2*Δ)) H A 1 (2^(j+j)) ≤
        W * (((2:ℝ)^j)^(-(E Q)))^2 := by
  have hf := ho.continuousOn_covariance (ho.extracts hs) H A zero_lt_one zero_lt_one
  obtain ⟨B,hB⟩ := (ho.isCompact.image_of_continuousOn hf).bddAbove
  refine ⟨max 1 (B+2*D),le_max_left _ _,fun Q hQ Δ hΔ j => ?_⟩
  have hu : covariance Q (Reheat.profile Q) H A 1 1 ≤ B := hB (Set.mem_image_of_mem _ hQ)
  have hv : covariance Q (fun t => t^(-2*Δ)) H A 1 1 ≤ B := by
    unfold covariance at hu ⊢
    rw [ho.power hQ hΔ _ zero_lt_one] at hu
    exact hu
  obtain ⟨x,y,hr⟩ := h Q hQ Δ hΔ
  exact (radial hr hα hD hv j).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))

theorem reflected_limit (ho : Reheat.Orbit P G η) (hS : Tendsto S atTop atTop)
    (hl : HasFieldLimit atTop (zoom P G ∘ S) Q) (hΔ : Scales Q Δ) (H A : Dipole) (j : ℕ) :
    Tendsto (fun i => covariance P G H A (S i) (2^(j+j)*S i)) atTop
      (𝓝 (covariance Q (fun t => t^(-2*Δ)) H A 1 (2^(j+j)))) := by
  have ht (t) (hu : 0 < t) : Tendsto (fun i => G (t*S i) / G (S i)) atTop
      (𝓝 (t^(-2*Δ))) := by
    rw [← ho.power (show Q ∈ cluster P G from ⟨S,hS,hl.1⟩) hΔ t hu]
    exact ho.ratio_at_limit hS hl.1 hu
  refine (tendsto_covariance_of_tendsto hl (g := fun i t => G (t*S i) / G (S i))
    (G := fun t => t^(-2*Δ)) H A (ht 1 zero_lt_one) (ht _ (show (0:ℝ) < 2^(j+j) by positivity))
    (by positivity) (by positivity)).congr' ?_
  filter_upwards [hS.eventually_gt_atTop 0] with i hi
  simpa only [one_mul, Function.comp_apply] using covariance_zoom P H A hi (ho.strict.positive _ hi)
    zero_lt_one (show (0:ℝ) < 2^(j+j) by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror
end
