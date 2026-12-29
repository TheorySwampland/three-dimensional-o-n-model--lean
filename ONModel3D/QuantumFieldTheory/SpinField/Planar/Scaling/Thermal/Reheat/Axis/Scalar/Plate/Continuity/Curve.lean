module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Derivative
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Link
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RealDeriv

/-! The derivative of a compressed translation is approximated
in operator norm by real differences. Applying the Schwarz
estimate to the divided difference makes the error independent
of the reflected measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D t : ℝ}

open Metric Set
open Critical.Rotation (cutLine)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {δ : ℝ}

private theorem error (hd : DifferentiableOn ℂ f (ball 0 δ)) (hb : ∀ z, ‖f z‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball 0 δ) :
    ‖dslope f 0 z - deriv f 0‖ ≤ (2 * (2/δ) / δ) * ‖z‖ := by
  have hδ : 0 < δ := (dist_nonneg.trans_lt hz)
  have hm : MapsTo f (ball 0 δ) (closedBall (f 0) 2) := by
    intro z _
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le ..).trans ((add_le_add (hb z) (hb 0)).trans_eq (by norm_num))
  have hds := (Complex.differentiableOn_dslope (ball_mem_nhds 0 hδ)).mpr hd
  have hbound {a : ℂ} (ha : a ∈ ball 0 δ) :=
    Complex.norm_dslope_le_div_of_mapsTo_ball hd hm ha
  have hs : MapsTo (dslope f 0) (ball 0 δ) (closedBall (dslope f 0 0) (2 * (2/δ))) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hbound hw) (hbound (mem_ball_self hδ)))
  simpa only [dist_eq_norm,sub_zero,dslope_same] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hds hs hz

end

def curve (B : Reflection Q) (i : Fin 3) (δ : ℝ) (z : ℂ) :=
  Rotation.physical (B.mirrors.axis 0) (cutLine 0 i δ z)

variable {δ s : ℝ} (B : Reflection Q) (i : Fin 3)

theorem curve_diff : DifferentiableOn ℂ (curve B i δ) (ball 0 δ) := by
  have he : Differentiable ℂ (cutLine 0 i δ) :=
    differentiable_pi.mpr fun j => by unfold cutLine; fun_prop
  exact (Rotation.physical_diff (B.mirrors.axis 0)).comp he.differentiableOn
    (fun z hz => Rotation.cutLine_margin 0 i (by simpa using hz))

def differential (B : Reflection Q) (i : Fin 3) (δ : ℝ) :=
  (deriv (curve B i δ) 0).adjoint

theorem differential_error (hs : 0 < s) (hδ : s < δ) (x : B.Space) :
    ‖differential B i δ x - (s⁻¹:ℂ) •
      ((curve B i δ s).adjoint x - (curve B i δ 0).adjoint x)‖ ≤
      (2 * (2/δ) / δ) * s * ‖x‖ := by
  have hz : (s:ℂ) ∈ ball (0:ℂ) δ := by simpa [abs_of_pos hs] using hδ
  have he := error (curve_diff B i) (fun z => Rotation.physical_bound
    (B.mirrors.axis 0) B.mirrors (cutLine 0 i δ z)) hz
  rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hs.ne'),slope_def_module,sub_zero,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,norm_sub_rev] at he
  have hn := (ContinuousLinearMap.adjoint
    (deriv (curve B i δ) 0 - (s:ℂ)⁻¹ • (curve B i δ s - curve B i δ 0))).le_of_opNorm_le
    ((ContinuousLinearMap.adjoint.norm_map _).trans_le he) x
  rw [map_sub,map_smulₛₗ,map_sub,map_inv₀,Complex.conj_ofReal,sub_apply,smul_apply,sub_apply] at hn
  exact hn

theorem adjoint_move (hs : |s| < δ) :
    ∃ f : Probe → Probe, ∀ (Q : FieldLaw 2) (B : Reflection Q) p,
      (curve B i δ s).adjoint (B.vector p) = B.vector (f p) := by
  let d := offset i δ s
  have hd : 0 ≤ d 0 := offset_nonneg i hs
  let w := -(coordinateFieldMirror 0).reflect d
  have hw : 0 ≤ w 0 := by
    simp only [w,Pi.neg_apply,coordinateFieldMirror_reflect_apply,ite_true,neg_neg]
    exact hd
  refine ⟨fun p => move p w hw,fun Q H p => ?_⟩
  rw [curve,Rotation.cutLine_real]
  change (Rotation.physical (H.mirrors.axis 0) (fun a => (d a:ℂ))).adjoint (H.vector p) = _
  rw [Rotation.physical_adjoint _ H.mirrors d hd hw]
  exact physical_move H p w hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
