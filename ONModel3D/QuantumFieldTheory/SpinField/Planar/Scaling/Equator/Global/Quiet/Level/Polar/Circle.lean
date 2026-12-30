module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Exponent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Ring

/-! The whole sphere insertion is fixed by every angular translation
and by reflection. Pairing against a function of it turns an integral
of a rotating half-plane trace into a single trace times the angle. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical Critical.Interaction Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_twice)
open Dyson (rotated rotated_continuous sweep primitive)
open Sphere (whole wholeLp half roundSample roundSample_ae round_limit whole_ae)
open scoped Topology InnerProductSpace Matrix

variable {Q : FieldLaw 2} {c Δ : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hm : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

theorem round_tilt (θ d : ℝ) (n : ℕ) (y : Point 2) :
    Sphere.round d n (tiltMatrix θ *ᵥ y) = Sphere.round d n y := by
  rw [Sphere.round_apply,Sphere.round_apply]
  exact congrArg (fun u : ℝ => (1 + u^2/4)^(-d) * smoothTransition ((n:ℝ) + 1 - u^2))
    (Stress.Geometry.radius_mulVec (tiltMatrix_orthogonal θ) y)

theorem round_read_tilt (θ : ℝ) (n : ℕ) (w : Field 2) :
    (c • tiltField θ w) (componentTest 0 (Sphere.round (3-Δ) n)) =
    (c • w) (componentTest 0 (Sphere.round (3-Δ) n)) := by
  change c * tiltField θ w _ = c * w _
  rw [tiltField_apply]
  refine congrArg (c * w ·) (SchwartzMap.ext fun y => ?_)
  rw [tiltTest_apply]
  erw [componentTest_apply,componentTest_apply]
  rw [round_tilt]

include hm hΔ in
theorem whole_tilt {θ : ℝ} (ht : MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure) :
    (whole hu) ∘ tiltField θ =ᵐ[Q.toMeasure] whole hu := by
  let U := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ ht
  have h (n : ℕ) : U (roundSample hu n) = roundSample hu n := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ ht).trans
      ((ht.quasiMeasurePreserving.ae_eq_comp (roundSample_ae hu n)).trans ?_)
    exact Filter.EventuallyEq.trans (.of_forall fun w => round_read_tilt θ n w) (roundSample_ae hu n).symm
  have hl := round_limit hu hm hΔ
  have he : U (wholeLp hu hm) = wholeLp hu hm :=
    tendsto_nhds_unique ((U.continuous.tendsto _).comp hl) (hl.congr fun n => (h n).symm)
  have ha : ⇑(U (wholeLp hu hm)) =ᵐ[Q.toMeasure] whole hu ∘ tiltField θ :=
    (Lp.coeFn_compMeasurePreserving _ ht).trans (ht.quasiMeasurePreserving.ae_eq_comp (whole_ae hu hm))
  rw [he] at ha
  exact ha.symm.trans (whole_ae hu hm)

theorem invariant_inner {D x : Lp ℝ 2 Q.toMeasure}
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hD : ∀ θ, rotated ht D θ = D)
    (hmD : Lp.compMeasurePreserving _ hm D = D) :
    ⟪doubled hm (sweep ht x),D⟫_ℝ = 2 * π * ⟪x,D⟫_ℝ := by
  let J := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ hm
  have hJ (y : Lp ℝ 2 Q.toMeasure) : ⟪J y,D⟫_ℝ = ⟪y,D⟫_ℝ := by
    have e := J.inner_map_map y D
    rw [show J D = D from hmD] at e
    exact e
  have he (s : ℝ) : ⟪D,rotated ht x s⟫_ℝ = ⟪D,x⟫_ℝ := by
    rw [← hD s]
    exact (Lp.compMeasurePreservingₗᵢ ℝ _ (ht s)).inner_map_map D x |>.trans
      (congrArg (fun z => ⟪z,x⟫_ℝ) (hD s).symm)
  have hs : ⟪sweep ht x,D⟫_ℝ = π * ⟪x,D⟫_ℝ := by
    rw [real_inner_comm,sweep,primitive,intervalIntegral.integral_of_le pi_pos.le,
      ← integral_inner ((rotated_continuous ht x).intervalIntegrable 0 π).1]
    simp_rw [he]
    rw [setIntegral_const,volume_real_Ioc_of_le pi_pos.le,sub_zero,smul_eq_mul,real_inner_comm]
  change ⟪sweep ht x + J (sweep ht x),D⟫_ℝ = _
  rw [inner_add_left,hJ,hs]
  ring

include hΔ in
theorem circle_pair (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    {T : ℝ} {D x : Lp ℝ 2 Q.toMeasure}
    (hx : sweep ht x = half hu) (hD : ⇑D =ᵐ[Q.toMeasure] fun w => exp (T * whole hu w)) :
    ⟪wholeLp hu hm,D⟫_ℝ = 2 * π * ⟪x,D⟫_ℝ := by
  have h (f : Field 2 → Field 2) (hf : MeasurePreserving f Q.toMeasure Q.toMeasure)
      (he : whole hu ∘ f =ᵐ[Q.toMeasure] whole hu) : Lp.compMeasurePreserving f hf D = D := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving D hf).trans ((hf.quasiMeasurePreserving.ae_eq_comp hD).trans ?_)
    exact (he.fun_comp (fun x => exp (T * x))).trans hD.symm
  have hw : wholeLp hu hm = doubled hm (half hu) :=
    Lp.ext ((whole_ae hu hm).trans (doubled_ae hm (half hu)).symm)
  rw [hw,← hx]
  refine invariant_inner hm ht (fun s => h _ (ht s) (whole_tilt hu hm hΔ (ht s))) (h _ hm ?_)
  exact .of_forall fun w => by rw [Function.comp_apply,whole,whole,zeroMirror_twice,add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
