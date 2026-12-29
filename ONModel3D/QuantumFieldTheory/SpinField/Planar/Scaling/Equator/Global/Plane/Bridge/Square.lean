module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! # Time reflection in the critical Gibbs state identifies the conditional square -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

open NonGaussian.Threshold (free_at_chi state_at_chi betaChi_pos)
open Stiffness.Markov (given_mul given_mirror mirror_measurable)
variable {F : Config → ℝ}

/-- The geometric mean is exact after conditioning on the whole plane,
even though reflection positivity on each finite table gives only a bound. -/
theorem conditional_square (hν : IsFreeBoundaryState betaChi ν) (hc : Continuous F)
    (hd : DependsOn F (lower 0 0)) :
    ν.toMeasure[pair F | observed 2 (level 0 0)] =ᵐ[ν.toMeasure]
      fun σ => (given ν (level 0 0) F σ)^2 := by
  have h : Stiffness.IsPhase betaChi ν := by
    refine ⟨by rw [free_unique hν free_at_chi]; exact state_at_chi.stationary,
      free_isGibbs hν,?_⟩
    rw [magnetization_free hν,norm_zero,state_at_chi.zero]
  let G := fun σ => F (reindex (mirror 0 0) σ)
  have hF : Integrable F ν.toMeasure := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hG : Integrable G ν.toMeasure :=
    (hc.comp (reindex _).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi : Integrable (F * G) ν.toMeasure :=
    (hc.mul (hc.comp (reindex _).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf := (measurable_observed hc.measurable hd).stronglyMeasurable
  have hg : StronglyMeasurable[observed 2 (upper 0 0)] G := mirror_measurable hf
  have he := given_mul betaChi_pos h hF hf hG hg hi
  have hr : given ν (level 0 0) G =ᵐ[ν.toMeasure] given ν (level 0 0) F :=
    given_mirror betaChi_pos h hF
  have hq : pair F = F * G := funext fun _ => mul_comm _ _
  rw [hq]
  filter_upwards [he,hr] with σ hσ hr'
  exact hσ.trans (by rw [Pi.mul_apply,hr',sq])

theorem conditional_root (hν : IsFreeBoundaryState betaChi ν) (hc : Continuous F)
    (hd : DependsOn F (lower 0 0)) (hp : ∀ σ, 0 < F σ) :
    (fun σ => Real.sqrt (ν.toMeasure[pair F | observed 2 (level 0 0)] σ)) =ᵐ[ν.toMeasure]
      given ν (level 0 0) F := by
  have hh : 0 ≤ᵐ[ν.toMeasure] given ν (level 0 0) F :=
    condExp_nonneg (.of_forall fun σ => (hp σ).le)
  filter_upwards [conditional_square hν hc hd, hh] with σ he hf
  exact (congrArg Real.sqrt he).trans (Real.sqrt_sq hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
