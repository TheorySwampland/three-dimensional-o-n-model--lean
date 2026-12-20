module

public import ONModel3D.StatisticalMechanics.Directional.RecordLaw
public import ONModel3D.StatisticalMechanics.Directional.Discrete

/-! Relative entropy and total variation of the finite reported labels.
Variation is in the event convention of ising-ii/random.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def entropy (B : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :=
  ∑ u, M.law B μ u * (Real.log (M.law B μ u) - Real.log (M.law B ν u))

def variation (B : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :=
  ∑ u, max (M.law B μ u - M.law B ν u) 0

theorem variation_eq (B : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    M.variation B μ ν = (1/2 : ℝ) * ∑ u, |M.law B μ u - M.law B ν u| :=
  discrete_tv _ _ (M.sum_law B μ) (M.sum_law B ν)

theorem variation_event (B : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    M.variation B μ ν = ⨆ E : Finset (M.Word B), |(∑ u ∈ E, M.law B μ u) - ∑ u ∈ E, M.law B ν u| :=
  Directional.variation_event _ _ (M.sum_law B μ) (M.sum_law B ν)

theorem observation_depends (B : Finset Site) (z : M.Record) :
    DependsOn (M.likelihood B z) (B : Set Site) := by
  intro x y h
  exact Finset.prod_congr rfl fun i hi => congrArg (fun s => M.prob s (z i)) (h i hi)

theorem law_test (B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    (f : M.Word B → ℝ) :
    ∑ u, M.law B μ u * f u =
      ∫ σ, ∑ u, M.likelihood B (M.extend B u) σ * f u ∂μ.toMeasure := by
  unfold law mass
  simp only [← integral_mul_const]
  exact (integral_finsetSum _ fun u _ =>
    ((M.likelihood_continuous B (M.extend B u)).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)).symm

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
