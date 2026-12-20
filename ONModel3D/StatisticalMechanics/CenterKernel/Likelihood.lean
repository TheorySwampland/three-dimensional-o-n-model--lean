module

public import ONModel3D.StatisticalMechanics.CenterKernel.Signal
public import ONModel3D.StatisticalMechanics.CenterKernel.Factor
public import ONModel3D.StatisticalMechanics.CenterKernel.Prediction
public import ONModel3D.StatisticalMechanics.CenterKernel.Ratio

/-! The two likelihoods contributed by the region outside a cut. The first
is evaluated at a spin configuration and the second at a Gaussian record,
center-kernel/latent.md, lines 11–36. -/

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

def average (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ) (D Γ : Finset Site)
    (F : SpinConfiguration N → ℝ) : ℝ :=
  (∫ τ, F τ * freeWeight β (Γ \ D) τ ∂ρ.toMeasure) / ∫ τ, freeWeight β Γ τ ∂ρ.toMeasure

private theorem positive (ρ : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) (hp : ∀ σ, 0 < F σ) :
    0 < ∫ σ, F σ ∂ρ.toMeasure := by
  rw [integral_pos_iff_support_of_nonneg (fun σ => (hp σ).le)
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Set.eq_univ_of_forall (s := Function.support F) (fun σ => (hp σ).ne'),measure_univ]
  exact zero_lt_one

theorem average_pos (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ) (D Γ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) (hp : ∀ σ, 0 < F σ) :
    0 < average ρ β D Γ F :=
  div_pos (positive ρ (hf.mul (continuous_freeWeight _ _))
    (fun _ => mul_pos (hp _) (freeWeight_pos _ _ _)))
    (positive ρ (continuous_freeWeight _ _) (freeWeight_pos _ _))

theorem continuous_average {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [FirstCountableTopology X]
    (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ) (D Γ : Finset Site)
    {F : X → SpinConfiguration N → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (fun x => average ρ β D Γ (F x)) := by
  unfold average
  refine Continuous.div_const ?_ _
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := ρ.toMeasure) (f := fun x τ => F x τ * freeWeight β (Γ \ D) τ)
    (hf.mul ((continuous_freeWeight _ _).comp continuous_snd)) isCompact_univ

def likelihood (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ)
    (D Γ : Finset Site) (I : Finset LatticeBond) (σ : SpinConfiguration N) : ℝ :=
  average ρ β D Γ (fun τ => Real.exp ⟪signal I (inside D) β σ,signal I (outside D) β τ⟫_ℝ)

def evidence (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ)
    (D Γ : Finset Site) (I : Finset LatticeBond) (z : Layer N I) : ℝ :=
  average ρ β D Γ (fun τ => gauss (signal I (outside D) β τ) z)

theorem likelihood_pos (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ)
    (D Γ : Finset Site) (I : Finset LatticeBond) (σ : SpinConfiguration N) :
    0 < likelihood ρ β D Γ I σ :=
  average_pos ρ β D Γ
    (continuous_const.inner (𝕜 := ℝ) (continuous_signal I (outside D) β)).rexp
    (fun _ => Real.exp_pos _)

theorem continuous_likelihood (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ)
    (D Γ : Finset Site) (I : Finset LatticeBond) : Continuous (likelihood ρ β D Γ I) :=
  continuous_average ρ β D Γ
    (F := fun σ τ => Real.exp ⟪signal I (inside D) β σ,signal I (outside D) β τ⟫_ℝ)
    (((continuous_signal _ _ _).comp continuous_fst).inner (𝕜 := ℝ)
      ((continuous_signal _ _ _).comp continuous_snd)).rexp

theorem depends_likelihood (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ)
    (Γ : Finset Site) (h : ∀ e ∈ I, inside D e ∈ S) :
    DependsOn (likelihood ρ β D Γ I) (S : Set Site) := by
  intro σ τ he
  unfold likelihood
  rw [depends_signal h β he]

theorem continuous_gauss {X : Type} [TopologicalSpace X]
    {u v : X → Layer N I} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => gauss (u x) (v x)) :=
  ((hu.inner (𝕜 := ℝ) hv).sub ((hu.norm.pow 2).div_const 2)).rexp

theorem evidence_pos (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ)
    (D Γ : Finset Site) (I : Finset LatticeBond) (z : Layer N I) :
    0 < evidence ρ β D Γ I z :=
  average_pos ρ β D Γ (continuous_gauss (continuous_signal I (outside D) β) continuous_const)
    (fun _ => kernel_pos _ _)

theorem continuous_evidence (ρ : ProbabilityMeasure (SpinConfiguration N)) (β : ℝ)
    (D Γ : Finset Site) (I : Finset LatticeBond) : Continuous (evidence ρ β D Γ I) :=
  continuous_average ρ β D Γ
    (F := fun z τ => gauss (signal I (outside D) β τ) z)
    (continuous_gauss ((continuous_signal I (outside D) β).comp continuous_snd) continuous_fst)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
