module

public import ONModel3D.StatisticalMechanics.CenterKernel.Observation

/-! Signed likelihood ratios at the original layer and the Gaussian
intermediate layer, center-kernel/latent.md, lines 11–36. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)} {T : Finset Site} {I : Finset LatticeBond}

open Prism
open UniqueCFT.Observation.Gaussian (kernel_pos kernel_mul)
local notation "gauss" => UniqueCFT.Observation.Gaussian.kernel

def label (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ) (D U V : Finset Site)
    (σ : SpinConfiguration N) : ℝ :=
  signed (likelihood ρ β D U (bridges D U) σ) (likelihood ρ β D V (bridges D U) σ)

def estimate (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ) (D U V : Finset Site) :
    Predictor (Layer N (bridges D U)) where
  value z := signed (evidence ρ β D U (bridges D U) z) (evidence ρ β D V (bridges D U) z)
  continuous := continuous_signed (continuous_evidence _ _ _ _ _) (continuous_evidence _ _ _ _ _)
    (evidence_pos _ _ _ _ _) (evidence_pos _ _ _ _ _)
  bound z := signed_bound (evidence_pos _ _ _ _ _ z) (evidence_pos _ _ _ _ _ z)

theorem Cut.depends_label (h : Cut D S T U V) (ρ : ProbabilityMeasure (SpinConfiguration N))
    (β : ℝ) : DependsOn (label ρ β D U V) (S : Set Site) := by
  intro σ τ he
  exact congrArg₂ signed (depends_likelihood ρ β U h.start he)
    (depends_likelihood ρ β V h.start he)

theorem Cut.posterior (h : Cut D S T U V) (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β)
    (ω τ : SpinConfiguration N) :
    Posterior D (volumeLaw β U 0 ω) (volumeLaw β V 0 τ) (label ρ β D U V) :=
  signed_test (continuous_likelihood ρ β D U _) (continuous_likelihood ρ β D V _)
    (likelihood_pos _ _ _ _ _) (likelihood_pos _ _ _ _ _) (continuous_freeWeight β D)
    (integral_likelihood hρ hβ h.left rfl ω) (integral_likelihood hρ hβ h.right h.same.symm τ)
    ((h.depends_label ρ β).mono (Finset.coe_subset.mpr h.small))

theorem Cut.predicts (h : Cut D S T U V) (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β)
    (ω τ : SpinConfiguration N) :
    Predicts D (volumeLaw β U 0 ω) (volumeLaw β V 0 τ) (total D (bridges D U) β)
      (estimate ρ β D U V) := by
  intro z F hf hF
  let H (σ : SpinConfiguration N) := F σ * gauss (total D (bridges D U) β σ) z
  have hc : Continuous H := hf.mul (continuous_gauss (continuous_total _ _ _) continuous_const)
  have hi (p : ProbabilityMeasure (SpinConfiguration N)) : Integrable H p.toMeasure :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_mul_const,mass,integral_add_measure (hi _) (hi _)]
  unfold H
  rw [integral_evidence hρ hβ h.left rfl ω z F hf hF,
    integral_evidence hρ hβ h.right h.same.symm τ z F hf hF,← mul_sub,← mul_add,mul_assoc]
  refine congrArg (_ * ·) ?_
  rw [mul_comm]
  exact (signed_mul (evidence_pos _ _ _ _ _ _) (evidence_pos _ _ _ _ _ _)).symm

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
