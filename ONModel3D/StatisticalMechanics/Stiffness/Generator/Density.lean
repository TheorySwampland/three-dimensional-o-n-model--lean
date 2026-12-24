module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Mixture

/-! The twist kernel is the mean of one continuous function of the spins.
This function is bilinear in the two generators, and so is the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Generator

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T T' S S' : SpinSpace N →L[ℝ] SpinSpace N} {i j : Fin 3} {x : Site}

/-- Contact term minus the product of the two currents. -/
def density (β : ℝ) (T S : SpinSpace N →L[ℝ] SpinSpace N) (i j : Fin 3) (x : Site)
    (σ : SpinConfiguration N) : ℝ :=
  (if i = j ∧ x = 0 then β / 2 *
    (⟪T (σ 0).val, S (σ (Pi.single i 1)).val⟫_ℝ +
     ⟪S (σ 0).val, T (σ (Pi.single i 1)).val⟫_ℝ) else 0) -
    current β T i 0 σ * current β S j x σ

theorem continuous_site (x : Site) : Continuous fun σ : SpinConfiguration N => (σ x).val :=
  continuous_subtypeVal.comp (continuous_apply x)

theorem continuous_current : Continuous (current β T i x) :=
  continuous_const.mul ((T.continuous.comp (continuous_site x)).inner (continuous_site _))

theorem continuous_contact : Continuous fun σ : SpinConfiguration N =>
    ⟪T (σ 0).val, S (σ (Pi.single i 1)).val⟫_ℝ + ⟪S (σ 0).val, T (σ (Pi.single i 1)).val⟫_ℝ :=
  ((T.continuous.comp (continuous_site 0)).inner (S.continuous.comp (continuous_site _))).add
    ((S.continuous.comp (continuous_site 0)).inner (T.continuous.comp (continuous_site _)))

theorem continuous_density : Continuous (density β T S i j x) := by
  refine Continuous.sub ?_ (continuous_current.mul continuous_current)
  split_ifs
  · exact continuous_const.mul continuous_contact
  · exact continuous_const

theorem integrable_of_continuous {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Integrable F ν.toMeasure :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem twist_eq_integral : twist β ν T S i j x = ∫ σ, density β T S i j x σ ∂ν.toMeasure := by
  have hc : Integrable (fun σ : SpinConfiguration N => if i = j ∧ x = 0 then β / 2 *
      (⟪T (σ 0).val, S (σ (Pi.single i 1)).val⟫_ℝ +
       ⟪S (σ 0).val, T (σ (Pi.single i 1)).val⟫_ℝ) else 0) ν.toMeasure := by
    split_ifs
    · exact integrable_of_continuous (continuous_const.mul continuous_contact)
    · exact integrable_zero _ _ _
  refine Eq.trans ?_ (integral_sub hc
    (integrable_of_continuous (continuous_current.mul continuous_current))).symm
  unfold twist
  dsimp only
  refine congrArg (· - _) ?_
  split_ifs
  · exact (integral_const_mul _ _).symm
  · exact (integral_zero _ _).symm

theorem density_add_left (σ : SpinConfiguration N) :
    density β (T + T') S i j x σ = density β T S i j x σ + density β T' S i j x σ := by
  simp only [density, current, add_apply, inner_add_left, inner_add_right]
  split_ifs <;> ring

theorem density_add_right (σ : SpinConfiguration N) :
    density β T (S + S') i j x σ = density β T S i j x σ + density β T S' i j x σ := by
  simp only [density, current, add_apply, inner_add_left, inner_add_right]
  split_ifs <;> ring

theorem density_smul_left (c : ℝ) (σ : SpinConfiguration N) :
    density β (c • T) S i j x σ = c * density β T S i j x σ := by
  simp only [density, current, smul_apply, real_inner_smul_left,
    real_inner_smul_right]
  split_ifs <;> ring

theorem density_smul_right (c : ℝ) (σ : SpinConfiguration N) :
    density β T (c • S) i j x σ = c * density β T S i j x σ := by
  simp only [density, current, smul_apply, real_inner_smul_left,
    real_inner_smul_right]
  split_ifs <;> ring

theorem twist_add_left :
    twist β ν (T + T') S i j x = twist β ν T S i j x + twist β ν T' S i j x := by
  simp only [twist_eq_integral, density_add_left]
  exact integral_add (integrable_of_continuous continuous_density)
    (integrable_of_continuous continuous_density)

theorem twist_add_right :
    twist β ν T (S + S') i j x = twist β ν T S i j x + twist β ν T S' i j x := by
  simp only [twist_eq_integral, density_add_right]
  exact integral_add (integrable_of_continuous continuous_density)
    (integrable_of_continuous continuous_density)

theorem twist_smul_left (c : ℝ) : twist β ν (c • T) S i j x = c * twist β ν T S i j x := by
  simp only [twist_eq_integral, density_smul_left, integral_const_mul]

theorem twist_smul_right (c : ℝ) : twist β ν T (c • S) i j x = c * twist β ν T S i j x := by
  simp only [twist_eq_integral, density_smul_right, integral_const_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Generator
end
