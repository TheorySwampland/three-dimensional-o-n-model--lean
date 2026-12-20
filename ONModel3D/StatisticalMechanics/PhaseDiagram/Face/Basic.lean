module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Classification

/-! A stationary Gibbs law maximizing one fixed coordinate
and its absolutely continuous Gibbs components. The claim about the
full mean is valid even when the maximal norm is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Face

variable {N : ℕ+} {β : ℝ} {e : Fin N}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

structure IsMaximal (β : ℝ) (e : Fin N) (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  stationary : IsTranslationInvariant μ
  gibbs : IsGibbsState β μ
  coordinate : magnetization μ e = spontaneousMagnetization N β

def Dominated (β : ℝ) (e : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  IsGibbsState β ν ∧ ∃ μ : ProbabilityMeasure (SpinConfiguration N),
    IsMaximal β e μ ∧ ν.toMeasure ≪ μ.toMeasure

theorem IsMaximal.dominated (h : IsMaximal β e μ) : Dominated β e μ :=
  ⟨h.gibbs, μ, h, Measure.AbsolutelyContinuous.rfl⟩

theorem IsMaximal.mean (h : IsMaximal β e μ) :
    magnetization μ = spontaneousMagnetization N β • EuclideanSpace.single e 1 := by
  let v : SpinSpace N := EuclideanSpace.single e 1
  have hv : ‖v‖ = 1 := by simp [v,EuclideanSpace.single,PiLp.norm_single]
  have hi : ⟪v,magnetization μ⟫_ℝ = spontaneousMagnetization N β := by
    simp [v,EuclideanSpace.inner_single_left,h.coordinate]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_magnetization_le h.stationary h.gibbs) 2
  have hp := (spontaneousMagnetization_mem_Icc N β).1
  change magnetization μ = spontaneousMagnetization N β • v
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hp,hv,mul_one,real_inner_smul_left,hi]
  linarith only [hn]

theorem IsMaximal.of_mean (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hm : magnetization μ = spontaneousMagnetization N β • EuclideanSpace.single e 1) :
    IsMaximal β e μ := by
  refine ⟨ht,hg,?_⟩
  rw [hm]
  simp

theorem exists_maximal (β : ℝ) (e : Fin N) :
    ∃ μ : ProbabilityMeasure (SpinConfiguration N), IsMaximal β e μ ∧ IsErgodicGibbsState β μ := by
  let v : MagnetizationSphere N β :=
    ⟨spontaneousMagnetization N β • EuclideanSpace.single e 1,by
      simp [norm_smul,EuclideanSpace.single,PiLp.norm_single,Real.norm_of_nonneg
        (spontaneousMagnetization_mem_Icc N β).1]⟩
  obtain ⟨μ,hμ,hm⟩ := exists_ergodic_with_mean v
  exact ⟨μ,.of_mean hμ.2.1 hμ.1 hm,hμ⟩

end Face

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
