module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MarkKernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.PureConditional
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Pressure

/-! Continuous finite-window readings for the variational expression in
continuity/quenched.md (1). The logarithm is taken before mixing phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

namespace Perturbation

variable {N : ℕ+} (P : Perturbation N) {β B : ℝ}

def localReading (β x : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  P.linear x (σ 0) + ∑ j, P.c j * P.logMark β Λ (some j) σ

def localValue (β x : ℝ) (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  ∫ σ, P.localReading β x Λ σ ∂ν.toMeasure

theorem continuous_localReading (β x : ℝ) (Λ : Finset Site) :
    Continuous (P.localReading β x Λ) :=
  ((P.continuous_linear x).comp (continuous_apply 0)).add
    (continuous_finsetSum _ fun j _ => (P.continuous_logMark β Λ (some j)).const_mul _)

theorem abs_localReading_le (β x : ℝ) (hlin : ∀ v, |P.linear x v| ≤ B)
    (hB : ∀ j v, |P.mark j v| ≤ B) (Λ : Finset Site) (σ : SpinConfiguration N) :
    |P.localReading β x Λ σ| ≤ B + ∑ j, P.c j * B := by
  refine (abs_add_le _ _).trans (add_le_add (hlin _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (P.coeff j)]
  exact mul_le_mul_of_nonneg_left (P.abs_logMark_le β Λ hB _ _) (P.coeff j)

theorem localValue_apply (β x : ℝ) (Λ : Finset Site)
    (ν : ProbabilityMeasure (SpinConfiguration N)) :
    P.localValue β x Λ ν = (∫ σ, P.linear x (σ 0) ∂ν.toMeasure) +
      ∑ j, P.c j * ∫ σ, P.logMark β Λ (some j) σ ∂ν.toMeasure := by
  have hi (j : Fin 3) (_ : j ∈ Finset.univ) :
      Integrable (fun σ => P.c j * P.logMark β Λ (some j) σ) ν.toMeasure :=
    ((P.continuous_logMark β Λ (some j)).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hl : Integrable (fun σ => P.linear x (σ 0)) ν.toMeasure :=
    ((P.continuous_linear x).comp (f := fun σ : SpinConfiguration N => σ 0)
      (continuous_apply 0)).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold localValue localReading
  rw [integral_add hl (integrable_finsetSum _ hi),integral_finsetSum _ hi]
  simp only [integral_const_mul]

theorem continuous_localValue (β x : ℝ) (Λ : Finset Site) :
    Continuous (P.localValue β x Λ) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,P.continuous_localReading β x Λ⟩ : C(SpinConfiguration N,ℝ))

theorem integral_linear (x : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    (∫ σ, P.linear x (σ 0) ∂ν.toMeasure) =
      x * magnetization ν P.i + P.δ * magnetization ν P.j := by
  have hi (i : Fin N) : Integrable (fun σ => (σ 0).val i) ν.toMeasure :=
    (integrable_spin ν 0).eval_piLp i
  simp only [linear,magnetization_apply]
  rw [integral_add ((hi P.i).const_mul _) ((hi P.j).const_mul _),
    integral_const_mul,integral_const_mul]

theorem tendsto_localValue (x : ℝ) (ν : Length.Family N β) (hp : IsPureGibbsState β ν.val) :
    Tendsto (fun r => P.localValue β x (box r) ν.val) atTop (𝓝 (P.value x ν)) := by
  obtain ⟨_,_,_,hm⟩ := P.exists_bounds x
  simp_rw [P.localValue_apply,P.integral_linear,P.value_apply]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ => ?_)
  exact (tendsto_log_conditional hp (P.continuous_factor (some j))
    (Real.exp_pos _) (P.factor_mem hm (some j))).const_mul _

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
