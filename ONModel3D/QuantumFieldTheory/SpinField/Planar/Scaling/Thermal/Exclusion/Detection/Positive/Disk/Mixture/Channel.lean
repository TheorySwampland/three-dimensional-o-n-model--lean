module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Estimate

/-! One report family can use a general sigma-finite output
space, including all outcomes of a finite Gaussian experiment. -/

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

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]

structure Channel (ν : Measure Y) where
  report : Y → Report
  joint : Integrable (fun p : Y × Angle => (report p.1).value p.2) (ν.prod vacuum)
  total : ∀ᵐ σ ∂vacuum, (∫ y, (report y).value σ ∂ν) = 1

namespace Channel

variable (A : Channel ν)

theorem recover {s : Set Angle} (hs : MeasurableSet s) :
    Integrable (fun y => ∫ σ in s, (A.report y).value σ ∂vacuum) ν ∧
    (∫ y, ∫ σ in s, (A.report y).value σ ∂vacuum ∂ν) = vacuum.real s := by
  let F (y : Y) (σ : Angle) := s.indicator (A.report y).value σ
  have hi : Integrable (uncurry F) (ν.prod vacuum) := by
    refine (A.joint.indicator (hs.preimage measurable_snd)).congr (.of_forall fun p => ?_)
    by_cases hh : p.2 ∈ s <;> simp [hh,F,uncurry]
  simp_rw [← integral_indicator hs]
  refine ⟨hi.integral_prod_left,Eq.trans (integral_integral_swap (f := F) hi) ?_⟩
  have he : (∫ σ, s.indicator (fun _ => (1:ℝ)) σ ∂vacuum) = vacuum.real s := by
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [A.total] with σ hh
  by_cases hm : σ ∈ s <;> simp [F,hm,hh]

end Channel
end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
