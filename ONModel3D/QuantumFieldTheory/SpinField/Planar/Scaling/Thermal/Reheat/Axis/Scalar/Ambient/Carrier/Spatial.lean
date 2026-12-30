module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Orbit
import Mathlib.Tactic.FinCases

/-! Lift the planar shifts to all represented future records by their word pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier

open Critical Filter MeasureTheory QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero measurable_move)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTime slabTest)
open Reheat.Axis.Surface.Lift (Cut Steps Wick Positive act observe observeNeg)
open scoped Topology ContDiff InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.Probe (Traces Clock)
open Reheat.Axis.Surface.Lift (positive_cons heat_add observe_move)
open Recovery.Plane (vacuum vacuum_ae)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H} {Ω : H}
    {hS : IsRawField S} {hQ : Q ∈ family S} {T : Traces hm}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] H}

open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis.Divergence
open Equator.Rigid.Special.Axis.Divergence.Field (spatial)

variable {V : Plane → H →L[ℂ] H}

structure Realizes (hS : IsRawField S) (hQ : Q ∈ family S) (T : Traces hm)
    (C : ℂ → H →L[ℂ] H) (Ω : H) (B : Cut → H →L[ℂ] H)
    (J : Lp ℂ 2 Q.toMeasure →L[ℂ] H) (V : Plane → H →L[ℂ] H) : Prop
    extends Represents hS hQ T C Ω B J where
  shifts : Radial.Shifts C V
  space : ∀ (y : Plane) {x : Lp ℂ 2 Q.toMeasure}, x ∈ future hS hQ T →
    translate hS hQ (spatial y) x ∈ future hS hQ T →
    J (translate hS hQ (spatial y) x) = V y (J x)

variable (r : Represents hS hQ T C Ω B J)
    (hv : Radial.Shifts C V)
    (h : ∀ (y : Plane) {l m : Steps}, Surface.Lift.Positive l → Surface.Lift.Positive m →
      ⟪act C B l Ω,V y (act C B m Ω)⟫_ℂ =
        ∫ w, ((observe T l 0 (zeroMirror w) * observe T m 0 (move (spatial y) w) : ℝ) : ℂ)
          ∂Q.toMeasure)

include r h

private theorem pair_shift (y : Plane) {x z : Lp ℂ 2 Q.toMeasure}
    (hx : x ∈ future hS hQ T) (hz : z ∈ future hS hQ T) :
    ⟪J x,V y (J z)⟫_ℂ = ⟪reverse hS hQ x,translate hS hQ (spatial y) z⟫_ℂ := by
  refine pair (X := basis hS hQ T) (A := J) (B := (V y).comp J)
    (C := (reverse hS hQ).toContinuousLinearMap)
    (D := (translate hS hQ (spatial y)).toContinuousLinearMap) (fun i j => ?_) hx hz
  change ⟪J (word hS hQ T i.val),V y (J (word hS hQ T j.val))⟫_ℂ =
    ⟪reverse hS hQ (word hS hQ T i.val),translate hS hQ (spatial y) (word hS hQ T j.val)⟫_ℂ
  rw [r.exact_word i.property,r.exact_word j.property,h y i.property j.property,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [reverse_ae hS hQ (word hS hQ T i.val),
    (mirror_preserving hS hQ).quasiMeasurePreserving.ae_eq_comp (word_ae hS hQ T i.val),
    translate_ae hS hQ (spatial y) (word hS hQ T j.val),
    (Surface.stationary hS hQ (spatial y)).quasiMeasurePreserving.ae_eq_comp
      (word_ae hS hQ T j.val)] with w h₁ h₂ h₃ h₄
  dsimp only [Function.comp_apply] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,RCLike.inner_apply]
  simp [mul_comm]

include hv in
theorem realizes : Realizes hS hQ T C Ω B J V := by
  refine ⟨r,hv,fun y x hx hz => ?_⟩
  let z := translate hS hQ (spatial y) x
  have hneg : spatial (-y) = -spatial y := by
    funext i
    fin_cases i <;> simp [spatial]
  have hh : ⟪J z,V y (J x)⟫_ℂ = ⟪J z,J z⟫_ℂ :=
    (pair_shift r h y hz hx).trans (r.gram hz hz).symm
  have hc : ⟪J x,V (-y) (J z)⟫_ℂ = ⟪J x,J x⟫_ℂ := by
    rw [pair_shift r h (-y) hx hz,hneg,translate_add,neg_add_cancel,translate_zero,r.gram hx hx]
  have he : ⟪V y (J x),J z⟫_ℂ = ⟪J x,J x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      hv.adjoint,hc]
  have hi : ⟪V y (J x),V y (J x)⟫_ℂ = ⟪J x,J x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      hv.adjoint,← mul_apply_eq_comp,← hv.add,neg_add_cancel,hv.zero,one_apply_eq_self]
  change J z = _
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,he,hi,hh,sub_self,sub_self,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier
end
