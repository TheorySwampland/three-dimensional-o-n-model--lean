module

public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Volume
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Cylinder

/-! Continuity and order of the conditional expectation in the field, and the
Gibbs equations for every continuous test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace Topology


variable {N : ℕ+} {β : ℝ} {e : Spin N} {h : ℝ} {Λ : Finset Site}

/-- Joint continuity in the inverse temperature, the field and the exterior spins. -/
theorem continuous_fieldResample_joint (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ)) :
    Continuous fun p : (ℝ × Spin N × ℝ) × SpinConfiguration N =>
      fieldResample p.1.1 p.1.2.1 p.1.2.2 Λ F p.2 := by
  let X := (ℝ × Spin N × ℝ) × SpinConfiguration N
  have hb : Continuous fun p : X => fun x => (p.2 x).val := continuous_pi fun x =>
    continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd)
  have he : Continuous fun p : X × Pattern N Λ => p.1.1.2.1.val :=
    continuous_subtypeVal.comp (continuous_fst.comp (continuous_snd.comp
      (continuous_fst.comp continuous_fst)))
  have hh : Continuous fun p : X × Pattern N Λ => p.1.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
  have ht : Continuous fun p : X × Pattern N Λ =>
      Real.exp (p.1.1.2.2 * ∑ i, ⟪p.1.1.2.1.val, (p.2 i).val⟫_ℝ) := by
    have hi (i : ↥Λ) : Continuous fun p : X × Pattern N Λ => (p.2 i).val :=
      continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)
    have hs : Continuous fun p : X × Pattern N Λ => ∑ i, ⟪p.1.1.2.1.val, (p.2 i).val⟫_ℝ :=
      continuous_finsetSum _ fun i _ => he.inner (𝕜 := ℝ) (hi i)
    exact (hh.mul hs).rexp
  have hf : Continuous fun p : X × Pattern N Λ => F (fillRegion Λ p.1.2 p.2) :=
    F.continuous.comp ((continuous_fillRegion Λ).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hβ : Continuous fun p : X => p.1.1 := continuous_fst.comp continuous_fst
  refine (continuous_finiteExpectation hβ hb (hf.mul ht)).div
    (continuous_finiteExpectation hβ hb ht) fun p => ?_
  have hp := resample_pos (β := p.1.1) (Λ := Λ) (fieldTilt_pos p.1.2.1 p.1.2.2 Λ) p.2
  simp only [resample, fieldTilt_fill] at hp
  exact hp.ne'

theorem continuous_fieldResample (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) : Continuous (fieldResample β e h Λ F) :=
  (continuous_fieldResample_joint Λ F).comp
    (continuous_const (y := (β, e, h)) |>.prodMk continuous_id)

theorem continuous_fieldUpdate (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) :
    Continuous (fieldUpdate β e h Λ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [integral_fieldUpdate]
  exact continuous_fieldResample β e h Λ F

/-- The update reads only the spins outside the region. -/
theorem fieldResample_fill (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    fieldResample β e h Λ F (fillRegion Λ σ η) = fieldResample β e h Λ F σ := by
  simp only [fieldResample_eq, resample_fill]

theorem fieldResample_const (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) (c : ℝ)
    (σ : SpinConfiguration N) : fieldResample β e h Λ (.const _ c) σ = c := by
  simp [← integral_fieldUpdate]

theorem fieldResample_mono {F G : C(SpinConfiguration N, ℝ)} (hf : ∀ σ, F σ ≤ G σ)
    (σ : SpinConfiguration N) : fieldResample β e h Λ F σ ≤ fieldResample β e h Λ G σ := by
  rw [← integral_fieldUpdate, ← integral_fieldUpdate]
  exact integral_mono (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hf

theorem abs_fieldResample_le (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    |fieldResample β e h Λ F σ| ≤ ‖F‖ := by
  rw [← integral_fieldUpdate, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := (fieldUpdate β e h Λ σ).toMeasure)
    (Eventually.of_forall F.norm_coe_le_norm)

/-- The Gibbs equations hold for every continuous test of the full configuration. -/
theorem isFieldGibbs_iff {ν : ProbabilityMeasure (SpinConfiguration N)} :
    IsFieldGibbs β e h ν ↔ ∀ (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ)),
      (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, fieldResample β e h Λ F σ ∂ν.toMeasure := by
  constructor
  · intro hν Λ F
    simp only [← integral_fieldUpdate]
    refine integral_of_cylinder (continuous_fieldUpdate β e h Λ) (fun S G => ?_) F
    simp only [integral_fieldUpdate]
    exact hν Λ S G
  · exact fun hν Λ S F => hν Λ (observe F)

theorem fieldResample_zero (β : ℝ) (e : Spin N) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    fieldResample β e 0 Λ F σ = resample β Λ F σ := by
  have ht : fieldTilt e 0 Λ = 1 := by
    ext τ
    change Real.exp (0 * _) = 1
    rw [zero_mul, Real.exp_zero]
  have h1 : resample β Λ (1 : C(SpinConfiguration N, ℝ)) σ = 1 := by
    simp [← integral_updateLaw]
  rw [fieldResample_eq, ht, mul_one, h1, div_one]

theorem isFieldGibbs_zero {ν : ProbabilityMeasure (SpinConfiguration N)} :
    IsFieldGibbs β e 0 ν ↔ IsGibbsState β ν := by
  rw [isGibbsState_iff]
  refine forall_congr' fun Λ => forall_congr' fun S => forall_congr' fun F => ?_
  change (_ = ∫ σ, fieldResample β e 0 Λ (observe F) σ ∂ν.toMeasure) ↔ _
  simp only [fieldResample_zero]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
