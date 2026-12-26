module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Cost

/-! Control a conditional finite pattern by an independent redraw of its coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {I T : Type} [Fintype I] [AddCommGroup T] [Fintype T]
  {β h : ℝ} {p : Site →+ T}

variable {j : I ↪ T} {K : ℝ} {F : (I → Spin N) → ℝ}

omit [Fintype I] [Fintype T] [AddCommGroup T] in
theorem continuous_fill (σ : T → Spin N) :
    Continuous (overwrite j σ) := by
  classical
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ Set.range j
  · obtain ⟨x,rfl⟩ := hi
    simp only [overwrite_at]
    exact continuous_apply _
  simp only [overwrite_outside _ _ _ hi]
  exact continuous_const

theorem continuous_density (β h : ℝ) (p : Site →+ T) :
    Continuous fun σ : T → Spin N => Real.exp (Sign.action β p h σ) :=
  (((continuous_torusEnergy N p).const_mul β).add
    ((Activation.continuous_total 0 T).const_mul h)).rexp

theorem redraw (β h : ℝ) (p : Site →+ T) (j : I ↪ T) (σ : T → Spin N)
    (hF : Measurable F) (hp : ∀ η, 0 ≤ F η) (hb : ∀ η, ‖F η‖ ≤ K) :
    (∫ η, F η * Real.exp (Sign.action β p h (overwrite j σ η)) ∂spinProduct N I) ≤
      expense β h ^ Fintype.card I * (∫ η, F η ∂spinProduct N I) *
        ∫ η, Real.exp (Sign.action β p h (overwrite j σ η)) ∂spinProduct N I := by
  let μ := spinProduct N I
  let D (η : I → Spin N) := Real.exp (Sign.action β p h (overwrite j σ η))
  have hi : Integrable D μ :=
    ((continuous_density β h p).comp (continuous_fill σ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hf : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable K (ae_of_all _ hb)
  have hD (η : I → Spin N) :
      D η ≤ expense β h ^ Fintype.card I * ∫ w, D w ∂μ := by
    rw [← integral_const_mul]
    refine (le_of_eq ?_).trans (integral_mono (integrable_const (D η)) (hi.const_mul _) fun w =>
      action_le β h p j fun i h' => by rw [overwrite_outside _ _ _ h', overwrite_outside _ _ _ h'])
    rw [integral_const, probReal_univ, one_smul]
  have hd : Integrable (fun η => F η * D η) μ :=
    hi.bdd_mul hF.aestronglyMeasurable (ae_of_all _ hb)
  refine (integral_mono hd (hf.mul_const _) fun η =>
    mul_le_mul_of_nonneg_left (hD η) (hp η)).trans_eq ?_
  rw [integral_mul_const, ← mul_assoc, mul_comm (∫ η, F η ∂μ)]

theorem integral_field (β h : ℝ) (p : Site →+ T) (G : (T → Spin N) → ℝ) :
    (∫ σ, G σ ∂Ghost.law N β p h) =
      (∫ σ, G σ * Real.exp (Sign.action β p h σ) ∂spinProduct N T) /
        ((torusPartition N β p) * Activation.fieldFactor β p (0 : Fin N) h) := by
  rw [Ghost.law, Activation.integral_fieldLaw, integral_torusLaw, ← div_mul_eq_div_div]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun σ => ?_))
  simp only [Sign.action, torusWeight, Activation.total, Real.exp_add]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
