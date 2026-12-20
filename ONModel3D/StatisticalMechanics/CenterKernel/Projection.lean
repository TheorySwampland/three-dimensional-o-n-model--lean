module

public import ONModel3D.StatisticalMechanics.CenterKernel.Orthogonal
public import ONModel3D.StatisticalMechanics.CenterKernel.Exchange
public import ONModel3D.StatisticalMechanics.CenterKernel.Score

/-! The extra Gaussian information lies between two consecutive
posteriors. Orthogonality bounds its prediction error by the score
increment, center-kernel/latent.md, lines 11–27. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory UniqueCFT.Observation.Gaussian
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {N : ℕ+} {D B S : Finset Site} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {r s : SpinConfiguration N → ℝ} {H : SpinConfiguration N → E} {R : Predictor E}

def Predicts (D : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (H : SpinConfiguration N → E) (R : Predictor E) : Prop :=
  ∀ z (F : SpinConfiguration N → ℝ), Continuous F → DependsOn F (D : Set Site) →
    (∫ σ, F σ * kernel (H σ) z ∂μ.toMeasure) - (∫ σ, F σ * kernel (H σ) z ∂ν.toMeasure) =
      ∫ σ, F σ * kernel (H σ) z * R.value z ∂mass μ ν

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Predicts.step (h : Predicts D μ ν H R)
    (hH : Continuous H) (hd : DependsOn H (B : Set Site))
    (hr : Posterior D μ ν r) (hs : Posterior B μ ν s) (hb : D ⊆ B) (z : E) :
    (∫ σ, (R.value z-r σ)^2 * kernel (H σ) z ∂mass μ ν) ≤
      ∫ σ, (s σ-r σ)^2 * kernel (H σ) z ∂mass μ ν := by
  have hk : Continuous (fun σ => kernel (H σ) z) := by unfold kernel; fun_prop
  refine weighted_increment hr.continuous hs.continuous hk
    (fun _ => (kernel_pos _ _).le) (R.value z) ?_
  let F (σ : SpinConfiguration N) := R.value z - r σ
  have hf : Continuous F := continuous_const.sub hr.continuous
  have hF : DependsOn F (D : Set Site) :=
    fun _ _ he => congrArg (R.value z - ·) (hr.depends he)
  have hg : DependsOn (fun σ => F σ * kernel (H σ) z) (B : Set Site) := by
    intro σ τ he
    change F σ * kernel (H σ) z = F τ * kernel (H τ) z
    rw [hd he,hF (fun x hx => he x (hb hx))]
  exact (hs.test _ (hf.mul hk) hg).symm.trans (h z F hf hF)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
