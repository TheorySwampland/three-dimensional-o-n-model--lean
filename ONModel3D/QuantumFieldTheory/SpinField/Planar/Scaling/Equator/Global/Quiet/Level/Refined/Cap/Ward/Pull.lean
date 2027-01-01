module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Source
import Mathlib.Tactic.Ring

/-! Pairing a normalized exponential with its reflection pulls the
two-source exponential back to the original magnetic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real
open QFTInfra.Foundation (Point)
open Scalar (Test)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped Topology ENNReal RealInnerProductSpace

variable {Q : FieldLaw 2} {c Δ : ℝ} (s : Radial.System Q Δ)
    (d : Scalar.Law Q c Δ) (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

def pull (Q : FieldLaw 2) : Radial.Ambient Q →ₗᵢ[ℝ] Lp ℝ 2 Q.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (Sphere.scale_law Q (gain Q))

theorem pull_packet (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ⇑(pull Q (packet s c f hf)) =ᵐ[Q.toMeasure] fun ω => exp (Level.value c f ω) :=
  (Lp.coeFn_compMeasurePreserving _ (Sphere.scale_law Q (gain Q))).trans (packet_pull s c f hf)

theorem mirror_value (c : ℝ) (f : RealTest) (ω : Field 2) :
    Level.value c (pair f) ω = Level.value c f ω + Level.value c f (zeroMirror ω) := by
  have he : Collision.Mirror.reflect 0 f = (coordinateFieldMirror 0).reflectTest f := by
    refine SchwartzMap.ext fun x => ?_
    rw [Collision.Mirror.reflect_apply,Collision.Mirror.point]
    simp
  change c * ω (componentTest 0 (pair f)) =
    c * ω (componentTest 0 f) + c * zeroMirror ω (componentTest 0 f)
  have hv : zeroMirror ω (componentTest 0 f) = ω (componentTest 0 (Collision.Mirror.reflect 0 f)) :=
    zeroMirror_component ω 0 f
  rw [hv,he,← mul_add,← map_add]
  apply congrArg (c * ·)
  apply congrArg ω
  exact map_add _ _ _

theorem pull_mixed (a : Test Q c) :
    mixed hr (input d a) (input d a) =
      (‖a.wave‖^2)⁻¹ • pull Q (packet s c (pair a.f) (pair_compact a.support)) := by
  rw [mixed_self]
  apply Lp.ext
  filter_upwards [joint_ae hr (input d a) (input d a),input_ae d a,
    hr.quasiMeasurePreserving.ae_eq_comp (input_ae d a),
    Lp.coeFn_smul (‖a.wave‖^2)⁻¹ (pull Q (packet s c (pair a.f) (pair_compact a.support))),
    pull_packet s c (pair a.f) (pair_compact a.support)] with ω h hx hy hu hv
  simp only [Function.comp_apply] at hy
  rw [h,hx,hy,hu,Pi.smul_apply,smul_eq_mul,hv,mirror_value,exp_add,← inv_pow]
  ring

theorem pull_pairing (a : Test Q c) (Z : Radial.Ambient Q) :
    ⟪pull Q Z,mixed hr (input d a) (input d a)⟫ =
      ⟪Z,packet s c (pair a.f) (pair_compact a.support)⟫ / ‖a.wave‖^2 := by
  rw [pull_mixed s d hr,real_inner_smul_right,LinearIsometry.inner_map_map,div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
