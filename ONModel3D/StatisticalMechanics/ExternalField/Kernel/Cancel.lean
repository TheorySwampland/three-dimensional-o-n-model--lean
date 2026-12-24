module

public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Basic

/-! Cancel the field inside a region by its inverse factor. Zero-field
invariance of the remaining law is equivalent to the Gibbs equation in the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace Topology


variable {N : ℕ+} {β : ℝ} {e : Spin N} {h : ℝ} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem fieldTilt_mul_neg (e : Spin N) (h : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    fieldTilt e h Λ σ * fieldTilt e (-h) Λ σ = 1 := by
  change Real.exp _ * Real.exp _ = 1
  rw [← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero]

/-- A factor read outside the region passes through the update. -/
theorem resample_mul_exterior (β : ℝ) (Λ : Finset Site) (F G : C(SpinConfiguration N, ℝ))
    (hG : ∀ σ η, G (fillRegion Λ σ η) = G σ) (σ : SpinConfiguration N) :
    resample β Λ (F * G) σ = resample β Λ F σ * G σ := by
  simp only [resample, finiteExpectation, ContinuousMap.mul_apply, hG]
  simp_rw [mul_right_comm _ (G σ)]
  rw [integral_mul_const, div_mul_eq_mul_div]

theorem integral_sub_continuous (ν : ProbabilityMeasure (SpinConfiguration N))
    {F G : SpinConfiguration N → ℝ} (hF : Continuous F) (hG : Continuous G) :
    (∫ σ, F σ - G σ ∂ν.toMeasure) = (∫ σ, F σ ∂ν.toMeasure) - ∫ σ, G σ ∂ν.toMeasure :=
  integral_sub (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hG.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- The field equation on `Λ` from the zero-field equation for the cancelled law. -/
theorem integral_fieldResample_of_cancel
    (hc : ∀ G : C(SpinConfiguration N, ℝ),
      (∫ σ, (G σ - resample β Λ G σ) * fieldTilt e (-h) Λ σ ∂ν.toMeasure) = 0)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, fieldResample β e h Λ F σ ∂ν.toMeasure := by
  let W := fieldTilt e h Λ
  let V := fieldTilt e (-h) Λ
  let Q : C(SpinConfiguration N, ℝ) := ⟨_, continuous_fieldResample β e h Λ F⟩
  let A : C(SpinConfiguration N, ℝ) := ⟨_, continuous_resample β Λ (F * W)⟩
  have hw (σ) : W σ * V σ = 1 := fieldTilt_mul_neg e h Λ σ
  have hq (σ) : resample β Λ (W * Q) σ = A σ := by
    rw [resample_mul_exterior β Λ W Q (fieldResample_fill β e h Λ F)]
    change _ * fieldResample β e h Λ F σ = _
    rw [fieldResample_eq]
    exact mul_div_cancel₀ _ (resample_pos (fieldTilt_pos e h Λ) σ).ne'
  have key (G B : C(SpinConfiguration N, ℝ)) (hB : ∀ σ, resample β Λ (B * W) σ = A σ)
      (hG : ∀ σ, B σ * W σ * V σ = G σ) :
      (∫ σ, G σ ∂ν.toMeasure) = ∫ σ, A σ * V σ ∂ν.toMeasure := by
    have hz := hc (B * W)
    simp only [ContinuousMap.mul_apply, hB, sub_mul] at hz
    change (∫ σ, B σ * W σ * V σ - A σ * V σ ∂ν.toMeasure) = 0 at hz
    simp only [hG] at hz
    have hs := integral_sub_continuous ν (G := fun σ => A σ * V σ) G.continuous
      (A.continuous.mul V.continuous)
    exact sub_eq_zero.mp (hs.symm.trans hz)
  have h₁ := key F F (fun _ => rfl) fun σ => by rw [mul_assoc, hw, mul_one]
  have h₂ := key Q Q (fun σ => by rw [mul_comm Q W]; exact hq σ)
    fun σ => by rw [mul_assoc, hw, mul_one]
  exact h₁.trans h₂.symm

/-- Continuous cylinder tests suffice for the cancelled equation. -/
theorem cancel_of_cylinder
    (hc : ∀ (S : Finset Site) (G : C(Pattern N S, ℝ)),
      (∫ σ, (observe G σ - resample β Λ (observe G) σ) * fieldTilt e (-h) Λ σ ∂ν.toMeasure) = 0)
    (G : C(SpinConfiguration N, ℝ)) :
    (∫ σ, (G σ - resample β Λ G σ) * fieldTilt e (-h) Λ σ ∂ν.toMeasure) = 0 := by
  let V := fieldTilt e (-h) Λ
  let z := ∫ σ, V σ ∂ν.toMeasure
  have hz : z ≠ 0 := (integral_exp_pos (V.continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _))).ne'
  have hd (F : C(SpinConfiguration N, ℝ)) :
      (∫ σ, (F σ - resample β Λ F σ) * V σ ∂ν.toMeasure) = 0 ↔
        (∫ σ, F σ ∂(tiltLaw e (-h) Λ ν).toMeasure) =
          ∫ σ, ∫ τ, F τ ∂(updateLaw β Λ σ).toMeasure ∂(tiltLaw e (-h) Λ ν).toMeasure := by
    have hs := integral_sub_continuous ν (F := fun σ => F σ * V σ)
      (G := fun σ => resample β Λ F σ * V σ) (F.continuous.mul V.continuous)
      ((continuous_resample β Λ F).mul V.continuous)
    simp only [integral_updateLaw, sub_mul]
    rw [hs, sub_eq_zero, integral_tiltLaw, integral_tiltLaw, div_left_inj₀ hz]
  exact (hd G).mpr (integral_of_cylinder (continuous_updateLaw N β Λ)
    (fun S F => (hd (observe F)).mp (hc S F)) G)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
