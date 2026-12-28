module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Finite

/-! Relative entropy for a strictly positive continuous
likelihood detected by continuous test integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open InformationTheory
open scoped ENNReal

variable {J : Type} [Fintype J] {μ ν : Measure (Config J)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem relative {f : Test J} (hp : ∀ x, 0 < f x)
    (ht : ∀ g : Test J, (∫ x, g x ∂μ) = ∫ x, f x * g x ∂ν) :
    μ = ν.withDensity (fun x => ENNReal.ofReal (f x)) := by
  have hi : Integrable f ν := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have := isFiniteMeasure_withDensity_ofReal hi.2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_withDensity_eq_integral_toReal_smul f.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _).le,smul_eq_mul]
  exact ht ⟨_,g.continuous⟩

theorem divergence {f : Test J} (hp : ∀ x, 0 < f x)
    (ht : ∀ g : Test J, (∫ x, g x ∂μ) = ∫ x, f x * g x ∂ν) :
    klDiv μ ν = ENNReal.ofReal (∫ x, Real.log (f x) ∂μ) := by
  have he := relative hp ht
  have ha : μ ≪ ν := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have hl : llr μ ν =ᵐ[μ] fun x => Real.log (f x) := by
    have hr : μ.rnDeriv ν =ᵐ[ν] fun x => ENNReal.ofReal (f x) := by
      rw [he]
      exact Measure.rnDeriv_withDensity ν f.continuous.measurable.ennreal_ofReal
    filter_upwards [ha.ae_le hr] with x hx
    rw [llr,hx,ENNReal.toReal_ofReal (hp x).le]
  have hi : Integrable (llr μ ν) μ :=
    ((f.continuous.log (fun x => (hp x).ne')).integrable_of_hasCompactSupport
      (.of_compactSpace _)).congr hl.symm
  rw [klDiv_of_ac_of_integrable ha hi,integral_congr_ae hl]
  simp

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
