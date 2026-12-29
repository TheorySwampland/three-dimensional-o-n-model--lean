module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Posterior

/-! For a bounded report on the magnetic plane, dividing its
exterior prediction by its rim prediction gives an integrable
exterior weight of mass at most one. -/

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

structure Report where
  value : Angle → ℝ
  integrable : Integrable value vacuum
  nonneg : 0 ≤ᵐ[vacuum] value
  bound : value ≤ᵐ[vacuum] fun _ => 1

namespace Report

variable (A : Report)

def posterior (s : Set Site) := vacuum[A.value | observed 2 s]

theorem measured (s : Set Site) : Measurable[observed 2 s] (A.posterior s) :=
  stronglyMeasurable_condExp.measurable

theorem pos (s : Set Site) : 0 ≤ᵐ[vacuum] A.posterior s :=
  condExp_nonneg A.nonneg

theorem upper (s : Set Site) : A.posterior s ≤ᵐ[vacuum] fun _ => 1 := by
  have h := condExp_mono (m := observed 2 s) A.integrable (integrable_const _) A.bound
  rwa [condExp_const (observed_le _ _)] at h

def share := A.posterior (kept S) / A.posterior (band S)

theorem share_measured : Measurable[observed 2 (kept S)] (A.share S) :=
  (A.measured _).div ((A.measured _).mono (CenterPlane.observed_mono (band_subset S)) le_rfl)

theorem share_nonneg : 0 ≤ᵐ[vacuum] A.share S := by
  filter_upwards [A.pos (kept S),A.pos (band S)] with σ hb hd
  exact div_nonneg hb hd

theorem share_lintegral :
    (∫⁻ σ, ENNReal.ofReal (A.share S σ) ∂vacuum) ≤ 1 := by
  refine posterior_mass S ((A.measured _).mono (observed_le _ _) le_rfl) (A.measured _)
    (A.pos _) (A.pos _) ?_
  refine bias_band S (A.pos _) (A.pos _) integrable_condExp integrable_condExp ?_
  intro s hs
  have hh := CenterPlane.observed_mono (N := 2) (band_subset S) s hs
  unfold posterior
  rw [setIntegral_condExp (observed_le _ _) A.integrable hh,
    setIntegral_condExp (observed_le _ _) A.integrable hs]

theorem share_integrable : Integrable (A.share S) vacuum :=
  (lintegral_ofReal_ne_top_iff_integrable
    ((A.share_measured S).mono (observed_le _ _) le_rfl).aestronglyMeasurable
    (A.share_nonneg S)).mp ((A.share_lintegral S).trans_lt ENNReal.one_lt_top).ne

theorem share_mass : (∫ σ, A.share S σ ∂vacuum) ≤ 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (A.share_nonneg S)
    (A.share_integrable S).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (A.share_lintegral S)).trans_eq ENNReal.toReal_one

end Report
end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
