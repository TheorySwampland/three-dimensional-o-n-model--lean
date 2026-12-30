module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar.Test
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! Spin rotations commute with the actual conditional predictions,
including the change of lattice axis in the real frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion
open Exclusion.Wall (vacuum)
open Exclusion.Detection
open Stress.Fixed (Observable IsBoundedObservable prediction)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

open Critical Critical.Interaction
open NonGaussian.Threshold (free_at_chi)
open Uniqueness.Rank.Radial.Spin (Frame Color)
open Stress.Fixed (IsScalarProbe)
open Stiffness.Markov (given reindex integral_mul_condExp stronglyMeasurable_of_dependsOn integrable_mul)
open CenterPlane (observed observed_le condExp_eq_of_tests)
open Positive.Transfer (plane)
open Positive.Cross (Space backward)
open Mixing (borel borel_ae)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving)

abbrev Lattice := SpinConfiguration 2

variable {ν : ProbabilityMeasure Lattice} (hν : IsFreeBoundaryState betaChi ν)

theorem continuous_rotate (U : Frame) : Continuous (rotate U) :=
  continuous_pi fun i => (U.continuous.comp
    (continuous_subtypeVal.comp (continuous_apply i))).subtype_mk _

def rotateHomeo (U : Frame) : Lattice ≃ₜ Lattice where
  toFun := rotate U
  invFun := rotate U.symm
  left_inv _ := funext fun _ => Subtype.ext (U.symm_apply_apply _)
  right_inv _ := funext fun _ => Subtype.ext (U.apply_symm_apply _)
  continuous_toFun := continuous_rotate U
  continuous_invFun := continuous_rotate U.symm

theorem rotation (U : Frame) : MeasurePreserving (rotateHomeo U) vacuum vacuum :=
  (NonGaussian.Mesh.input_of_free free_at_chi).symmetric U

theorem conditional {Y : Observable} (h : IsScalarProbe Y) (U : Frame) (S : Set Site) :
    given Positive.Transfer.law S Y =ᵐ[vacuum] given Positive.Transfer.law S Y ∘ rotateHomeo U := by
  have hm : Measurable[observed 2 S,observed 2 S] (rotateHomeo U) := fun _ hE =>
    ⟨(rotateHomeo U).continuous.measurable hE.1,fun _ _ he => hE.2 _ _ fun x hx =>
      Subtype.ext (congrArg U (congrArg Subtype.val (he x hx)))⟩
  have hy : Integrable Y vacuum := h.bounded.integrable _
  have hg : Integrable (given Positive.Transfer.law S Y) vacuum := integrable_condExp
  refine condExp_eq_of_tests hy ((rotation U).integrable_comp_of_integrable hg)
    (stronglyMeasurable_condExp.measurable.comp hm) fun T hT => ?_
  let W : C(Lattice,ℝ) := T.comp ⟨_,(rotateHomeo U).symm.continuous⟩
  have he (σ : Lattice) : T σ = W (rotateHomeo U σ) := by
    exact congrArg T ((rotateHomeo U).symm_apply_apply σ).symm
  have hl : DependsOn W S := fun _ _ h' => hT fun x hx =>
    Subtype.ext (congrArg U.symm (congrArg Subtype.val (h' x hx)))
  have hi (σ : Lattice) : Y σ = Y (rotateHomeo U σ) :=
    (h.orthogonal U σ _ (fun _ => rfl)).symm
  change (∫ σ, Y σ * T σ ∂vacuum) =
    ∫ σ, given Positive.Transfer.law S Y (rotateHomeo U σ) * T σ ∂vacuum
  calc
    _ = ∫ σ, Y σ * W σ ∂vacuum := by
      rw [← (rotation U).integral_comp (rotateHomeo U).measurableEmbedding (fun σ => Y σ * W σ)]
      exact integral_congr_ae (.of_forall fun σ => congrArg₂ (· * ·) (hi σ) (he σ))
    _ = _ := by
      simp only [he]
      rw [(rotation U).integral_comp (rotateHomeo U).measurableEmbedding
        (fun σ => given Positive.Transfer.law S Y σ * W σ)]
      exact integral_mul_condExp hy (stronglyMeasurable_of_dependsOn hl) (integrable_mul hy W)

theorem borel_scalar {Y : Observable} (h : IsScalarProbe Y) (p : ℕ) (U : Frame) :
    ⇑(borel p Y) =ᵐ[vacuum] ⇑(borel p Y) ∘ rotateHomeo U := by
  refine (borel_ae h.bounded p).trans (Filter.EventuallyEq.trans ?_
    ((rotation U).quasiMeasurePreserving.ae_eq_comp (borel_ae h.bounded p)).symm)
  exact (backward p).quasiMeasurePreserving.ae_eq_comp (conditional h U (plane p))

theorem borel_center {Y : Observable} (h : IsBoundedObservable Y) (p : ℕ) :
    (∫ σ, borel p Y σ ∂vacuum) = ∫ σ, Y σ ∂vacuum := by
  have hg : Integrable (given Positive.Transfer.law (plane p) Y) vacuum := integrable_condExp
  rw [integral_congr_ae (borel_ae h p)]
  change (∫ σ, given Positive.Transfer.law (plane p) Y
    (reindex (Positive.Transfer.move p).symm σ) ∂vacuum) = _
  rw [← integral_map (backward p).aemeasurable,(backward p).map_eq]
  · exact integral_condExp (observed_le 2 (plane p))
  rw [(backward p).map_eq]
  exact hg.aestronglyMeasurable

include hν in
theorem swapped : MeasurePreserving (reindex (N := 2) (turn 0)) ν.toMeasure vacuum := by
  have he := free_unique hν free_at_chi
  rw [show vacuum = ν.toMeasure by rw [he]]
  exact turn_preserving hν _

def restore : Space →ₗᵢ[ℝ] Lp ℝ 2 ν.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (swapped hν)

structure Scalar (ν : ProbabilityMeasure Lattice) (z : Lp ℝ 2 ν.toMeasure) : Prop where
  center : (∫ σ, z σ ∂ν.toMeasure) = 0
  spin : ∀ U, ⇑z =ᵐ[ν.toMeasure] ⇑z ∘ rotateHomeo U

theorem scalar {Y : Observable} {r : ℕ} (h : Dose.Scalar.Test ν r Y) (p : ℕ) :
    Scalar ν (restore hν (borel p (exchange Y))) := by
  let b := borel p (exchange Y)
  have hb : ⇑(restore hν b) =ᵐ[ν.toMeasure] ⇑b ∘ reindex (turn 0) :=
    Lp.coeFn_compMeasurePreserving b (swapped hν)
  constructor
  · rw [integral_congr_ae hb]
    change (∫ σ, b (reindex (turn 0) σ) ∂ν.toMeasure) = 0
    rw [← integral_map (swapped hν).aemeasurable, (swapped hν).map_eq]
    · unfold b
      rw [borel_center (exchange_bounded h.scalar.bounded),
        exchange_integral hν h.scalar.bounded,h.center]
    rw [(swapped hν).map_eq]
    exact Lp.aestronglyMeasurable b
  intro U
  have hU : MeasurePreserving (rotateHomeo U) ν.toMeasure ν.toMeasure :=
    (NonGaussian.Mesh.input_of_free hν).symmetric U
  exact hb.trans (((swapped hν).quasiMeasurePreserving.ae_eq_comp
    (borel_scalar (exchange_scalar h.scalar) p U)).trans
      (hU.quasiMeasurePreserving.ae_eq_comp hb).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed
end
