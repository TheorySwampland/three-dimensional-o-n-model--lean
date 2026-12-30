module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Unit

/-! Change coordinates between the real wall plane and the complex
plane in the physical vacuum construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Stiffness.Markov (reindex level)
open CenterPlane (observed)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Purity
open Selection.Network.Eliminate.Origin.Outside (turn turn_level turn_measurable turn_preserving)
open Wall (vacuum)
open Positive.Cross.Plane (State embed value measured agrees)
open Planar.Recovery.Plane (face)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

theorem carry_measured (x : Whole ν) :
    carry hν x ∈ lpMeas ℝ ℝ (observed 2 (Positive.Transfer.plane 0)) 2 vacuum := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have ht : Measurable[observed 2 (Positive.Transfer.plane 0),face]
      (reindex (N := 2) (turn 0).symm) := by
    refine Stiffness.Markov.measurable_reindex fun y => ?_
    have h := turn_level 0 ((turn 0).symm y)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_,(hg.measurable.comp ht).re.stronglyMeasurable, (carry_ae hν x).trans ?_⟩
  exact ((back_preserving hν).quasiMeasurePreserving.ae_eq_comp hx).fun_comp Complex.re

/-- Turn a whole plane vector to wall coordinates and take its real part. -/
def row : Whole ν →L[ℝ] State :=
  ((carry hν).codRestrict _ (carry_measured hν)).mkContinuous 1
    fun x => (carry_le hν x).trans_eq (one_mul _).symm

theorem row_embed (x : Whole ν) : embed (row hν x) = carry hν x := rfl

theorem row_norm : ‖row hν‖ ≤ 1 :=
  (row hν).opNorm_le_bound zero_le_one fun x => (carry_le hν x).trans_eq (one_mul _).symm

include hν in
theorem forward_preserving :
    MeasurePreserving (reindex (N := 2) (turn 0)) ν.toMeasure vacuum := by
  have h := turn_preserving hν 0
  rwa [← law_eq hν]

def planeLift : State →ₗ[ℝ] Lp ℂ 2 ν.toMeasure :=
  (Complex.ofRealCLM.compLpL 2 ν.toMeasure).toLinearMap.comp
    ((Lp.compMeasurePreservingₗ ℝ _ (forward_preserving hν)).comp embed.toLinearMap)

theorem planeLift_ae (x : State) :
    ⇑(planeLift hν x) =ᵐ[ν.toMeasure] fun σ => (embed x (reindex (turn 0) σ) : ℂ) :=
  (Complex.ofRealCLM.coeFn_compLpL _).trans
    ((Lp.coeFn_compMeasurePreserving (embed x) (forward_preserving hν)).fun_comp Complex.ofReal)

theorem planeLift_measured (x : State) :
    planeLift hν x ∈ lpMeas ℂ ℂ face 2 ν.toMeasure := by
  have ht : Measurable[face,observed 2 (Positive.Transfer.plane 0)]
      (reindex (N := 2) (turn 0)) := turn_measurable 0
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_,(Complex.measurable_ofReal.comp ((measured x).comp ht)).stronglyMeasurable,(planeLift_ae hν x).trans ?_⟩
  exact ((forward_preserving hν).quasiMeasurePreserving.ae_eq_comp (agrees x)).fun_comp Complex.ofReal

theorem planeLift_norm (x : State) : ‖planeLift hν x‖ = ‖x‖ := by
  let y := Lp.compMeasurePreserving _ (forward_preserving hν) (embed x)
  have hn : ‖y‖ = ‖x‖ := (Lp.norm_compMeasurePreserving _ _).trans (embed.norm_map x)
  refine Eq.trans ?_ hn
  apply le_antisymm
  · refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL y] with σ hσ
    exact (congrArg norm hσ).trans_le (Complex.norm_real _).le
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL y] with σ hσ
  exact (Complex.norm_real _).ge.trans_eq (congrArg norm hσ).symm

/-- Express a real wall vector on the original complex plane. -/
def upright : State →ₗᵢ[ℝ] Whole ν where
  toLinearMap := (planeLift hν).codRestrict ((lpMeas ℂ ℂ face 2 ν.toMeasure).restrictScalars ℝ)
    (planeLift_measured hν)
  norm_map' x := by
    change ‖planeLift hν x‖ = ‖x‖
    exact planeLift_norm hν x

theorem upright_ae (x : State) :
    ⇑(upright hν x).val =ᵐ[ν.toMeasure] fun σ => (embed x (reindex (turn 0) σ) : ℂ) :=
  planeLift_ae hν x

theorem row_upright (x : State) : row hν (upright hν x) = x := by
  apply embed.injective
  rw [row_embed]
  apply Lp.ext
  filter_upwards [carry_ae hν (upright hν x), (back_preserving hν).quasiMeasurePreserving.ae
    (upright_ae hν x)] with σ h₁ h₂
  rw [h₁,h₂,Complex.ofReal_re]
  congr 1
  funext y
  change σ ((turn 0).symm (turn 0 y)) = σ y
  rw [Equiv.symm_apply_apply]

theorem upright_origin (i : ℕ) : upright hν Positive.Disk.origin = (Plane.vacuum ν).val i := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [upright_ae hν Positive.Disk.origin, (forward_preserving hν).quasiMeasurePreserving.ae
    Positive.Disk.Gibbs.constant, UniqueCFT.Entropy.Planar.vacuum_ae face ν.toMeasure] with σ h₁ h₂ h₃
  exact h₁.trans ((congrArg Complex.ofReal h₂).trans (Complex.ofReal_one.trans h₃.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
