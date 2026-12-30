module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Flux

/-! Close the heat-space divergence from its Ward identity on magnetic point probes. -/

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

include A R

theorem smooth (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => stress J d x i j) future := by
  have h := (orbit A R i j).smooth R.wick.clock R.shifts
  refine (h.comp unpoint_smooth.contDiffOn fun x hx => hx).congr fun x _ => ?_
  simp only [Function.comp_apply,point_unpoint]

variable (hw : Motion.Ward Q (d.limitTensor S Q))
include hw

theorem ward {P : Potential} (hP : ∀ i j, HasCompactSupport ⇑(P i j)) (hPf : places P ⊆ future) :
    (∫ x, ∑ i, ∑ j, strain (velocity P) x i j • stress J d x i j) = 0 := by
  let F (x : Point 2) : E := ∑ i, ∑ j, strain (velocity P) x i j • stress J d x i j
  have hi : Integrable F :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_places (places_compact hP) hPf (strain_continuous P i j)
        (fun _ hx => strain_places hP hx i j) (smooth A R i j).continuousOn
  have hm : (∫ x, F x) ∈ cyclic C Ω B := by
    rw [← Submodule.starProjection_eq_self_iff,← (cyclic C Ω B).starProjection.integral_comp_comm hi]
    refine integral_congr_ae (.of_forall fun x => Submodule.starProjection_eq_self_iff.mpr ?_)
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    by_cases hx : x ∈ places P
    · rw [← Complex.coe_smul]
      exact Submodule.smul_mem _ _ (stress_member A R (hPf hx) i j)
    · rw [strain_places hP hx,zero_smul]
      exact Submodule.zero_mem _
  have hK := Smear.compact_moments hS hQ A.growth A.gap A.lower A.upper
  refine Smear.total R.toRepresents hK hm fun p => ?_
  let T (x : Point 2) (i j : Fin 3) := ⟪stress J d x i j,physical J p⟫_ℂ
  have ht := resting hw hP hPf p T
    (fun x i j => congrArg (fun z => ⟪z,physical J p⟫_ℂ) (symmetric J d x i j))
    (fun _ hx => stress_point A R hx p)
  have he (x : Point 2) :
      ⟪physical J p,F x⟫_ℂ = conj (∑ i, ∑ j, strain (velocity P) x i j • T x i j) := by
    simp only [F,T,inner_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.coe_smul,inner_smul_right,Complex.real_smul,map_mul,Complex.conj_ofReal,inner_conj_symm]
  change ⟪∫ x, F x,physical J p⟫_ℂ = 0
  rw [inner_eq_zero_symm,← integral_inner hi]
  simp only [he]
  rw [integral_conj,ht,map_zero]

theorem closed (i : Fin 2) (q : ℝ × Critical.Rotation.Plane) (hq' : q ∈ upper) : ∃ v,
    HasDerivAt (fun s : ℝ => flux J d i.succ (q.1+s,q.2)) v 0 ∧
    HasDerivAt (fun s : ℝ => flux J d 0 (q.1,q.2+EuclideanSpace.single i s)) v 0 := by
  let T := stress J d
  let b := Equiv.swap (1 : Fin 3) 2 i.succ
  have hx : point q ∈ future := hq'
  have h₀ : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun x => Divergence.Field.divergence T x (Pi.single (Equiv.swap 1 2 j) 1)) (point q) := by
    have h := (flux_orbit A R j).smooth R.wick.clock R.shifts
    have h₁ := (h.contDiffAt (Radial.upper_open.mem_nhds (show unpoint (point q) ∈ upper from hq'))).comp
      (point q) unpoint_smooth.contDiffAt
    refine (h₁.differentiableAt (by simp)).congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp only [Function.comp_apply,flux,oneForm,point_unpoint]
    rfl
  have hline (j : Fin 3) (c : Fin 3) : HasDerivAt
      (fun s : ℝ => Divergence.Field.divergence T (point q + s • Pi.single c 1) (Pi.single (Equiv.swap 1 2 j) 1))
      (fderiv ℝ (fun x => Divergence.Field.divergence T x (Pi.single (Equiv.swap 1 2 j) 1)) (point q) (Pi.single c 1)) 0 :=
    (hdiff j).hasFDerivAt.hasLineDerivAt (Pi.single c 1)
  have hc := divergence_closed (T := T) (symmetric J d) (smooth A R)
    (fun _ hP hPf => ward A R hw hP hPf) hx b 0
  refine ⟨_,(hline i.succ 0).congr_of_eventuallyEq (.of_forall fun s => ?_),?_⟩
  · exact congrArg (fun x => Divergence.Field.divergence T x (Pi.single b 1)) (point_time q s)
  · have h := hline 0 b
    rw [h₀,← hc] at h
    refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
    change Divergence.Field.divergence T (point (q.1,q.2+EuclideanSpace.single i s)) (Pi.single (Equiv.swap 1 2 0) 1) = _
    rw [h₀,point_side]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
