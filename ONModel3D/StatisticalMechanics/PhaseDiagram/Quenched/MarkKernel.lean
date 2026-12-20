module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Conditional
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Cost

/-! The original conditional expectation of a mark, continuity/quenched.md,
lines 23–29. Bounds on the logarithm hold for all boundary configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

namespace Perturbation

variable {N : ℕ+} (P : Perturbation N) {B : ℝ}

def factor (j : Option (Fin 3)) (v : Spin N) : ℝ := Real.exp (P.mark j v)

theorem continuous_factor (j : Option (Fin 3)) : Continuous (P.factor j) :=
  (P.continuous_mark j).rexp

theorem factor_mem (h : ∀ j v, |P.mark j v| ≤ B) (j : Option (Fin 3)) (v : Spin N) :
    P.factor j v ∈ Set.Icc (Real.exp (-B)) (Real.exp B) :=
  ⟨Real.exp_le_exp.mpr (abs_le.mp (h _ _)).1,Real.exp_le_exp.mpr (abs_le.mp (h _ _)).2⟩

theorem factor_none (v : Spin N) : P.factor none v = 1 := by
  rw [factor,P.mark_none,Real.exp_zero]

def logMark (β : ℝ) (Λ : Finset Site) (j : Option (Fin 3)) (σ : SpinConfiguration N) : ℝ :=
  Real.log (conditional β Λ (P.factor j) σ)

theorem conditional_factor_pos (β : ℝ) (Λ : Finset Site) (j : Option (Fin 3))
    (σ : SpinConfiguration N) : 0 < conditional β Λ (P.factor j) σ := by
  obtain ⟨_,_,_,h⟩ := P.exists_bounds 0
  exact (Real.exp_pos _).trans_le
    (conditional_mem β Λ (P.continuous_factor j) (P.factor_mem h j) σ).1

theorem continuous_logMark (β : ℝ) (Λ : Finset Site) (j : Option (Fin 3)) :
    Continuous (P.logMark β Λ j) :=
  (continuous_conditional β Λ (P.continuous_factor j)).log
    fun σ => (P.conditional_factor_pos β Λ j σ).ne'

theorem abs_logMark_le (β : ℝ) (Λ : Finset Site) (h : ∀ j v, |P.mark j v| ≤ B)
    (j : Option (Fin 3)) (σ : SpinConfiguration N) : |P.logMark β Λ j σ| ≤ B := by
  have hu := conditional_mem β Λ (P.continuous_factor j) (P.factor_mem h j) σ
  unfold logMark
  exact abs_le.mpr ⟨(Real.le_log_iff_exp_le (P.conditional_factor_pos β Λ j σ)).mpr hu.1,
    (Real.log_le_iff_le_exp (P.conditional_factor_pos β Λ j σ)).mpr hu.2⟩

theorem logMark_none (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    P.logMark β Λ none σ = 0 := by
  rw [logMark,conditional,← integral_patternLaw]
  simp only [P.factor_none,integral_const,probReal_univ,one_smul,Real.log_one]

theorem logMark_sum (β : ℝ) (Λ : Finset Site) (j : Option (Fin 3)) (σ : SpinConfiguration N) :
    (∑ k, if j = some k then P.logMark β Λ (some k) σ else 0) = P.logMark β Λ j σ := by
  cases j <;> simp [P.logMark_none]

theorem dependsOn_logMark (β : ℝ) {Λ : Finset Site} (hΛ : (0 : Site) ∈ Λ)
    (j : Option (Fin 3)) :
    DependsOn (P.logMark β Λ j) (↑(neighborhood Λ \ Λ) : Set Site) := by
  intro σ τ h
  exact congrArg Real.log (dependsOn_conditional β hΛ (P.factor j) h)

theorem exp_sub_logMark (β : ℝ) (Λ : Finset Site) (h : ∀ j v, |P.mark j v| ≤ B)
    (j : Option (Fin 3)) (σ : SpinConfiguration N) :
    Real.exp (P.mark j (σ 0) - P.logMark β Λ j σ) =
      conditionalRatio β Λ (P.continuous_factor j) (P.factor_mem h j) (Real.exp_pos _) σ := by
  rw [logMark,Real.exp_sub,Real.exp_log (P.conditional_factor_pos _ _ _ _)]
  rfl

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
