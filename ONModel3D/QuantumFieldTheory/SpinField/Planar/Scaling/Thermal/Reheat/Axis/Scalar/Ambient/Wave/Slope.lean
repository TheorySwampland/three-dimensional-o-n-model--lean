module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Derivative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Flux

/-! Differentiate the magnetic readings along the reflected physical stress orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave

open Critical Filter MeasureTheory QFTInfra.Foundation
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos fraction_le fraction_succ fraction_bound)
open Entry (block scale count_one)
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence
open Equator.Rigid.Special.Axis.Divergence.Field
  (Covariant point spatial point_move future_of_local complexify_inner complexify_mirror timeFlip
    timeFlip_point timeSign)
open Equator.Rigid.Special.Axis.Divergence.Slice (complexify complexify_ae complexify_norm)
open Equator.Rigid.Special.Axis.Divergence.Local (cool cool_bound)
open Equator.Rigid.Special.Axis.Divergence.Radial (Plane Shifts)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Carrier (Realizes mirror_preserving)
open Surface.Lift (Cut)
open scoped Topology InnerProductSpace Matrix

variable {S : LatticeFamily} {Q : FieldLaw 2} {d : Design}

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M} {T : Probe.Traces hm}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {B : Cut → E →L[ℂ] E} {Ω : E}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] E} {V : Critical.Rotation.Plane → E →L[ℂ] E}
    {hS : IsRawField S} {hQ : Q ∈ family S}
    (A : Cost S Q d) (R : Realizes hS hQ T C Ω B J V)
open Critical Filter MeasureTheory QFTInfra.Foundation
open Recovery.Plane (future)
open Stress (strain)
open Selection.Observation.Estimate.Discrete.Common.Stokes
  (Potential velocity velocity_compact velocity_trace)
open Selection.Network.Eliminate.Origin.Cap.Traction (strain_continuous)
open Equator.Rigid.Special.Axis.Divergence.Field
  (timeFlip timeFlip_point timeFlip_twice timeSign reflected reflected_compact reflected_places
    velocity_reflected strain_places places places_compact integral_flip integrable_places)
open scoped Topology Matrix ContDiff InnerProductSpace ComplexConjugate

open Equator.Rigid.Special.Axis.Divergence.Field
  (divergence_closed unpoint unpoint_smooth point_unpoint oneForm point_time point_side)
open Surface.Lift (cyclic)
open Equator.Rigid.Special.Axis.Divergence.Radial (upper)

open NonGaussian.Harmonic.Pair (axisPoint)
open Equator.Rigid.Special.Axis.Divergence.Field
  (flipMap flip_axis timeSign_sq future_open divergence_eq)
open Plate (derivative)

variable {s : ℝ} {P : Reflection Q} {D : ℝ}

theorem flip_point (s : ℝ) : timeFlip *ᵥ axisPoint s = axisPoint (-s) := by
  funext i
  fin_cases i <;> simp [timeFlip,axisPoint,Matrix.mulVec_diagonal]

theorem axial (s : ℝ) : point (s,0) = axisPoint s := by
  funext i
  fin_cases i <;> simp [point,axisPoint]

theorem axial_time (s : ℝ) : axisPoint s 0 = s := by simp [axisPoint]

def slope (J : Lp ℂ 2 Q.toMeasure →L[ℂ] E) (d : Design) (i j : Fin 3) (s : ℝ) :=
  fderiv ℝ (fun z => stress J d z i j) (axisPoint s) (Rotation.axis i)

include A R

theorem regular (hs : 0 < s) (p : Scalar.Probe) (i j : Fin 3) :
    DifferentiableAt ℝ (d.limitTensor S Q p.n p.label p.position i j) (axisPoint (-s)) := by
  have hx : 0 < flipMap (axisPoint (-s)) 0 := by
    change 0 < (timeFlip *ᵥ axisPoint (-s)) 0
    rwa [flip_point,neg_neg,axial_time]
  let U (z : Point 2) := ⟪stress J d (flipMap z) i j,physical J p⟫_ℂ
  have hU : DifferentiableAt ℝ U (axisPoint (-s)) :=
    ((differentiable A R hx i j).comp _ flipMap.differentiableAt).inner ℂ (differentiableAt_const _)
  refine ((Complex.reCLM.differentiableAt.comp _ hU).const_mul
    (timeSign i * timeSign j)).congr_of_eventuallyEq ?_
  filter_upwards [flipMap.continuous.continuousAt.eventually (future_open.mem_nhds hx)] with z hz
  change _ = timeSign i * timeSign j * (⟪stress J d (timeFlip *ᵥ z) i j,physical J p⟫_ℂ).re
  have hz' : 0 < (timeFlip *ᵥ z) 0 := hz
  rw [stress_point A R hz',timeFlip_twice,Complex.ofReal_re,← mul_assoc,mul_mul_mul_comm,
    timeSign_sq,timeSign_sq,one_mul,one_mul]

set_option maxHeartbeats 600000 in
theorem slope_member (hs : 0 < s) (i j : Fin 3) : slope J d i j s ∈ cyclic C Ω B := by
  let K := cyclic C Ω B
  let L := K.starProjection.restrictScalars ℝ
  let T (x : Point 2) := stress J d x i j
  have hx : 0 < axisPoint s 0 := by rwa [axial_time]
  have he : L ∘ T =ᶠ[𝓝 (axisPoint s)] T := by
    filter_upwards [future_open.mem_nhds hx] with z hz
    change K.starProjection (stress J d z i j) = stress J d z i j
    rw [Submodule.starProjection_eq_self_iff]
    exact stress_member A R (x := z) hz i j
  have hp := (L.hasFDerivAt.comp (axisPoint s) (differentiable A R hx i j).hasFDerivAt).fderiv
  rw [he.fderiv_eq] at hp
  change slope J d i j s ∈ K
  rw [← Submodule.starProjection_eq_self_iff]
  exact congrArg (fun g : Point 2 →L[ℝ] E => g (Rotation.axis i)) hp.symm

theorem slope_point (hs : 0 < s) (p : Scalar.Probe) (i j : Fin 3) :
    ⟪slope J d i j s,physical J p⟫_ℂ =
      -timeSign j • derivative (d.limitTensor S Q) i j i s p := by
  have hx : 0 < axisPoint s 0 := by rwa [axial_time]
  let v := Rotation.axis i
  let g := d.limitTensor S Q p.n p.label p.position i j
  have h₁ : HasDerivAt (fun t : ℝ => stress J d (axisPoint s + t • v) i j) (slope J d i j s) 0 :=
    (differentiable A R hx i j).hasFDerivAt.hasLineDerivAt v
  have h₂ := h₁.inner ℂ (hasDerivAt_const (0:ℝ) (physical J p))
  rw [inner_zero_right,zero_add] at h₂
  have h₃ : HasDerivAt (fun t : ℝ => g (axisPoint (-s) + t • (timeSign i • v)))
      (fderiv ℝ g (axisPoint (-s)) (timeSign i • v)) 0 :=
    (regular A R hs p i j).hasFDerivAt.hasLineDerivAt _
  have h₄ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (h₃.const_mul (timeSign i * timeSign j))
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < (axisPoint s + t • v) 0 := by
    have hc : Continuous fun t : ℝ => (axisPoint s + t • v) 0 := by fun_prop
    have hd : 0 < (axisPoint s + (0:ℝ) • v) 0 := by simpa only [zero_smul,add_zero] using hx
    exact (hc.tendsto 0).eventually (lt_mem_nhds hd)
  refine Eq.trans (h₂.unique (h₄.congr_of_eventuallyEq ?_)) ?_
  · filter_upwards [hpos] with t ht
    rw [stress_point A R ht,Matrix.mulVec_add,Matrix.mulVec_smul,flip_point,
      show timeFlip *ᵥ v = timeSign i • v from flip_axis i]
    rfl
  · rw [map_smul,smul_eq_mul,Complex.ofRealCLM_apply,Complex.real_smul,derivative,← Complex.ofReal_mul]
    change ((timeSign i * timeSign j * (timeSign i * fderiv ℝ g (axisPoint (-s)) v) : ℝ) : ℂ) =
      ((-timeSign j * -fderiv ℝ g (axisPoint (-s)) v : ℝ) : ℂ)
    rw [mul_mul_mul_comm,timeSign_sq,one_mul,neg_mul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
