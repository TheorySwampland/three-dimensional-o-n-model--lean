module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Riesz.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Shift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Derivative

/-! Compare norms in the physical sector and the magnetic probe space, including each directional derivative. -/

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

open Plate (Estimate displaced offset_separate offset_add bounded_slope_of_le cut_move move offset offset_nonneg)

private theorem slope_bound {B : Reflection Q} {F : Entries} (h : Estimate B F D) (hD : 0 < D)
    (hs : ∀ i j, Sphere.Translates (fun n l y => F n l y i j))
    {t : ℝ} (ht : 0 < t)
    (hd : ∀ (p : Scalar.Probe) (i j : Fin 3),
      DifferentiableAt ℝ (F p.n p.label p.position i j) (axisPoint (-t))) (i j k : Fin 3) :
    Bounded B.vector (derivative F i j k t) (64 * D * (t^4)⁻¹) := by
  obtain ⟨X,_,hX,he⟩ := (h (t/2) (half_pos ht) i j).exists (by positivity)
  have ha : 64 * D * (t^4)⁻¹ = 2 * (D * ((t/2)^3)⁻¹) / (t/4) := by field_simp; norm_num
  rw [ha]
  refine bounded_slope_of_le B k (show 0 < t/4 from by positivity) hX
    (g := displaced F i j k t) (fun p => ?_) (fun p s hst => ?_)
  · have h₁ := Stress.Insertion.Radial.through (hd p i j) (-Rotation.axis k)
    have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h₁
    unfold displaced derivative
    simpa only [smul_neg,sub_eq_add_neg,map_neg,Function.comp_def,
      Complex.ofRealCLM_apply,Complex.ofReal_neg] using h₂
  rw [cut_move B p k hst,he]
  have ha' := hs i j p.label p.position _ (offset_separate p k ht hst) (offset k (t/4) s)
  rw [offset_add] at ha'
  exact congrArg Complex.ofReal ha'.symm

theorem translates (d : Design) (S : LatticeFamily) (Q : FieldLaw 2) (i j : Fin 3) :
    Sphere.Translates (fun n l y => d.limitTensor S Q n l y i j) := by
  intro n l y x _ u
  have he : Root.relative (fun k => y k + u) (x+u) = Root.relative y x :=
    funext fun _ => add_sub_add_right_eq_sub _ _ _
  simp only [Design.limitTensor,he]

include R in
theorem gram (P : Reflection Q) (p q : Scalar.Probe) :
    ⟪physical J p,physical J q⟫_ℂ = ⟪P.vector p,P.vector q⟫_ℂ := by
  rw [P.gram]
  exact Smear.point_gram R.toRepresents p.label q.label p.positive q.positive

include A R

theorem span :
    cyclic C Ω B ≤ (Submodule.span ℂ (Set.range (physical J))).topologicalClosure := by
  let K := (Submodule.span ℂ (Set.range (physical J))).topologicalClosure
  have hk : K ≤ cyclic C Ω B := by
    apply Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨p,rfl⟩
    exact Smear.point_mem R.toRepresents p.label p.positive
  intro z hz
  change z ∈ K
  have hK := Smear.compact_moments hS hQ A.growth A.gap A.lower A.upper
  have h₀ : z - K.starProjection z ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal z
  have hp : K.starProjection z ∈ K := (K.orthogonalProjectionOnto z).property
  have he : z - K.starProjection z = 0 := by
    refine Smear.total R.toRepresents hK (Submodule.sub_mem _ hz (hk hp)) fun p => ?_
    have hp' : physical J p ∈ Submodule.span ℂ (Set.range (physical J)) :=
      Submodule.subset_span ⟨p,rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.le_topologicalClosure _ hp') h₀
  exact (sub_eq_zero.mp he).symm ▸ hp

theorem derivative_bound (h : Estimate P (d.limitTensor S Q) D) (hD : 0 < D)
    (hs : 0 < s) (i j : Fin 3) :
    ‖slope J d i j s‖ ≤ 64 * D * (s^4)⁻¹ := by
  obtain ⟨z,hz,hn,he⟩ := (slope_bound h hD (translates d S Q) hs
    (regular A R hs) i j i).exists (by positivity)
  have hm : ((-timeSign j : ℝ) : ℂ) • z ∈ P.span := P.span.smul_mem _ hz
  have hx := span A R (slope_member A R hs i j)
  have hn' : ‖slope J d i j s‖ = ‖((-timeSign j : ℝ) : ℂ) • z‖ := by
    refine norm_eq_of_gram hx hm (gram R P) fun p => ?_
    rw [slope_point A R hs,inner_smul_left,Complex.conj_ofReal,he,Complex.real_smul]
  have ht : |-timeSign j| = 1 := by unfold timeSign; split_ifs <;> norm_num
  rw [hn',norm_smul,Complex.norm_real,Real.norm_eq_abs,ht,one_mul]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
