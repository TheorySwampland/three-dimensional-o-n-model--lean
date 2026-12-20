module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Even

/-! The susceptibility normalization on every mesh. Only the pressure
bound is needed beyond the two-point input for convergence of all moments.
Strict positivity for signed probes is a separate lower estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}

theorem HasComponentPressure.even_le (hp : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    (a : Spacing) (i : Fin N) (f : RealTest) (m : ℕ) :
    (∫ σ, (F a σ (componentTest i f))^(2*m) ∂ν.toMeasure) ≤
      2 * (4 * Real.exp 1 * m)^m * (envelopeConstant * testSize f)^(2*m) :=
  even_integral_le_of_exp ν
    ((continuous_eval_const (componentTest i f)).comp (hF.continuous a))
    (mul_nonneg envelopeConstant_pos.le (apply_nonneg testSize f))
    (integral_component_sq_le ht hF a i f) (hp.integral_exp_le_sq ht hF a i f) m

/-- The joint law retains the same moment bound, with no enlargement of
constants in the passage to the limit. -/
theorem HasComponentPressure.even_limit_le (hp : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    {a : ℕ → Spacing} {μ : FieldLaw N}
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (i : Fin N) (f : RealTest) (m : ℕ) :
    (∫ ω, (ω (componentTest i f))^(2*m) ∂μ.toMeasure) ≤
      2 * (4 * Real.exp 1 * m)^m * (envelopeConstant * testSize f)^(2*m) :=
  le_of_tendsto' (hF.power_tendsto hl (componentTest i f) (2*m))
    (fun j => hp.even_le ht hF (a j) i f m)

/-- Convergence in law already implies convergence of the mixed moments on
that same sequence of meshes, with the same normalization. -/
theorem HasComponentPressure.fieldLimit_of_weak (hp : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    {a : ℕ → Spacing} {μ : FieldLaw N}
    (hw : Tendsto (fun j => ν.map (F (a j))) atTop (𝓝 μ)) :
    HasFieldLimit atTop (fun j => ν.map (F (a j))) μ := by
  refine hasFieldLimit_of_even_moments hw fun i m f => ?_
  refine ⟨2 * (4 * Real.exp 1 * m)^m * (envelopeConstant * testSize f)^(2*m),
    fun j => ⟨hF.integrable ν _ ((continuous_eval_const (componentTest i f)).pow _), ?_⟩⟩
  rw [hF.power_integral]
  exact hp.even_le ht hF (a j) i f m

theorem HasComponentPressure.exists_fieldLimit_subseq (hp : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    (a : ℕ → Spacing) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧
      HasFieldLimit atTop (fun j => ν.map (F ((a ∘ k) j))) μ := by
  obtain ⟨k, μ, hk, hw⟩ := exists_weak_subseq_of_nonneg ht hF a
  exact ⟨k, μ, hk, hp.fieldLimit_of_weak ht hF (a := a ∘ k) hw⟩

/-- The lower bound is needed only for each fixed nonzero real test,
with a threshold that is allowed to depend on that test. -/
theorem HasComponentPressure.exists_euclidean_subseq (hp : HasComponentPressure ν)
    (hν : IsCriticalSpinState ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    (hlower : ∀ (i : Fin N) (f : RealTest), f ≠ 0 →
      ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ b : Spacing, b.val ≤ δ →
        c ≤ ∫ σ, (F b σ (componentTest i f))^2 ∂ν.toMeasure)
    (a : ℕ → Spacing) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N), StrictMono k ∧ Vanishing (a ∘ k) ∧
      HasFieldLimit atTop (fun j => ν.map (F ((a ∘ k) j))) μ ∧ IsNondegenerate μ := by
  obtain ⟨k,μ,hk,hl⟩ := hp.exists_fieldLimit_subseq hν.stationary hF a
  exact ⟨k,μ,hk,ha.subseq hk,hl,hF.nondegenerate_limit hν (ha.subseq hk) hl hlower⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
