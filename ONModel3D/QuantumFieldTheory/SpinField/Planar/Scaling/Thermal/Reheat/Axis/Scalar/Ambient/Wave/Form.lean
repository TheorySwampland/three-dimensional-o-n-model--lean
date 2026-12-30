module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Result

/-! The thermal one-form has quadratic decay and its time component has the required axial norm. -/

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
  (timeSign_sq future_open divergence_eq)
open Plate (derivative)

variable {s : ℝ} {P : Reflection Q} {D : ℝ}

include A R

theorem components (hs : 0 < s) (j : Fin 3) :
    flux J d j (s,0) = ∑ i, slope J d i (Equiv.swap 1 2 j) s := by
  have hx : 0 < axisPoint s 0 := by rwa [axial_time]
  rw [flux,oneForm,axial,divergence_eq (differentiable A R hx)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (Equiv.swap 1 2 j)
    (fun l _ hl => by rw [Pi.single_eq_of_ne hl,zero_smul]) (by simp),
    Pi.single_eq_same,one_smul]
  rfl

theorem decay (h : Plate.Estimate P (d.limitTensor S Q) D) (hD : 0 < D) (hs : 1 ≤ s) (j : Fin 3) :
    ‖flux J d j (s,0)‖ ≤ 192 * D / s^2 := by
  have hs' := zero_lt_one.trans_le hs
  rw [components A R hs']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    derivative_bound A R h hD hs' i (Equiv.swap 1 2 j)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  calc
    _ = 192 * D / s^4 := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hs (by decide))

theorem norm_eq (h : Bounds P (d.limitTensor S Q) D) (hs : 0 < s) :
    ‖flux J d 0 (s,0)‖ = ‖h.vector s‖ := by
  have hm : flux J d 0 (s,0) ∈ cyclic C Ω B := by
    rw [components A R hs]
    exact Submodule.sum_mem _ fun i _ => slope_member A R hs _ _
  obtain ⟨hv,_,he⟩ := h.property hs
  refine norm_eq_of_gram (span A R hm) hv (gram R P) fun p => ?_
  rw [he,components A R hs,show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,sum_inner]
  have hzero : -timeSign 0 = 1 := by simp [timeSign]
  simp only [slope_point A R hs,hzero,one_smul]
  simp only [Scalar.divergence,Plate.derivative,← Complex.ofReal_sum,Finset.sum_neg_distrib]

theorem form (h : Plate.Estimate P (d.limitTensor S Q) D) (hD : 0 < D)
    (he : Plate.Euclidean Q (d.limitTensor S Q)) : Radial.Form C V (flux J d) := by
  have hw : Motion.Ward Q (d.limitTensor S Q) :=
    Motion.Response.ward he.response hS A.growth A.gap A.lower A.upper hQ he.regular
  exact ⟨flux_orbit A R,closed A R hw,192*D,fun j _ hs => decay A R h hD hs j⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
