module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Rest
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection

/-! Time-separated smooth magnetic products span the cyclic sector of the physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord integrate)
open Critical.Rotation (probes probes_bump radius_pos radius_tendsto mirrorTest mirrorPair
  mirrorTest_bumps chart_injective)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror IsUnitBumpAt)
open Equator.Rigid.Special.Axis.Divergence.Field (vector vector_ae)
open Equator.Rigid.Special.Axis.Divergence.Slice (complexify complexify_ae)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Recovery.Plane (future futureSpace)
open Recovery.Strong.Magnetic (info info_le evaluate)
open Reheat.Axis.Surface.Lift (Cut cyclic)
open Carrier (Represents mirror_preserving reverse_ae)
open Carrier.Total (contains_future range_eq Separate separate_total)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2}
    {n m : ℕ} {f : Fin n → RealTest} {g : Fin m → RealTest}
    {hS : IsRawField S} {hQ : Q ∈ family S}

def probesIn (f : Fin n → RealTest) : Prop :=
  (∀ i, HasCompactSupport ⇑(f i)) ∧ (∀ i, tsupport ⇑(f i) ⊆ future)

def magnetic (Q : FieldLaw 2) (l : Fin n → Fin 2) (f : Fin n → RealTest) :=
  vector Q.toMeasure (fun w => ∏ i, w (componentTest (l i) (f i)))

def test (Q : FieldLaw 2) (l : Fin n → Fin 2) (f : Fin n → RealTest) :=
  complexify Q (magnetic Q l f)

theorem magnetic_ae (hS : IsRawField S) (hQ : Q ∈ family S)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    ⇑(magnetic Q l f) =ᵐ[Q.toMeasure] fun w => ∏ i, w (componentTest (l i) (f i)) :=
  vector_ae (Stress.Shear.Net.Law.memLp_product (Reheat.family_regularLaw hS hQ).products _)

theorem test_ae (hS : IsRawField S) (hQ : Q ∈ family S)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    ⇑(test Q l f) =ᵐ[Q.toMeasure] fun w =>
      ((∏ i, w (componentTest (l i) (f i)) : ℝ) : ℂ) := by
  filter_upwards [complexify_ae (magnetic Q l f),magnetic_ae hS hQ l f] with w h₁ h₂
  exact h₁.trans (congrArg Complex.ofReal h₂)

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {T : Equator.Rigid.Special.Axis.Probe.Traces hm}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H} {Ω : H}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] H}
    (r : Represents hS hQ T C Ω B J)

theorem test_mem (hS : IsRawField S) (hQ : Q ∈ family S) (l : Fin n → Fin 2)
    (hf : probesIn f) : test Q l f ∈ futureSpace Q := by
  obtain ⟨X,hX,h⟩ := Equator.Rigid.Special.Axis.Divergence.Field.word_future
    (Reheat.family_regularLaw hS hQ) l hf.1 hf.2
  have he : magnetic Q l f = X := Lp.ext ((magnetic_ae hS hQ l f).trans hX.symm)
  rwa [test,he]

def window (J : Lp ℂ 2 Q.toMeasure →L[ℂ] H) (l : Fin n → Fin 2) (f : Fin n → RealTest) :=
  J (test Q l f)

include r in
theorem window_mem (l : Fin n → Fin 2) (hf : probesIn f) : window J l f ∈ cyclic C Ω B :=
  Carrier.Total.image r (test_mem hS hQ l hf)

private theorem reflect (f : RealTest) :
    Collision.Mirror.reflect 0 f = (coordinateFieldMirror 0).reflectTest f := by
  apply SchwartzMap.ext
  intro y
  rw [Collision.Mirror.reflect_apply, Collision.Mirror.point, mul_zero, Pi.single_zero, sub_zero]
  rfl

include r in
theorem window_gram (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (hf : probesIn f) (hg : probesIn g) :
    ⟪window J l f,window J k g⟫_ℂ =
      (RealWord Q (Fin.append l k) (mirrorTest 0 f g) : ℂ) := by
  rw [window,window,r.gram (contains_future hS hQ T (test_mem hS hQ l hf))
    (contains_future hS hQ T (test_mem hS hQ k hg)),L2.inner_def,RealWord,mixedMoment,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [reverse_ae hS hQ (test Q l f),
    (mirror_preserving hS hQ).quasiMeasurePreserving.ae_eq_comp (test_ae hS hQ l f),
    test_ae hS hQ k g] with w h₁ h₂ h₃
  dsimp only [Function.comp_apply] at h₁ h₂
  rw [h₁,h₂,h₃,Fin.prod_univ_add]
  simp only [mirrorTest,zeroMirror_component,reflect,Fin.append_left,Fin.append_right,
    RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul]
  exact mul_comm _ _

include r in
theorem annihilate {u : H} (hu : u ∈ cyclic C Ω B)
    (hz : ∀ (k : ℕ) (l : Fin k → Fin 2) (f : Fin k → RealTest),
      probesIn f → Separate f → ⟪u,window J l f⟫_ℂ = 0) : u = 0 := by
  let : Fact (info future ≤ inferInstanceAs (MeasurableSpace (Field 2))) := ⟨info_le _⟩
  let v := (futureSpace Q).starProjection (J.adjoint u)
  have hmem : v ∈ futureSpace Q := ((futureSpace Q).orthogonalProjectionOnto (J.adjoint u)).property
  have hv : J.adjoint u - v ∈ (futureSpace Q)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have he : v = 0 := by
    refine separate_total hS hQ T hmem fun k l f hc hf hs => ?_
    have hh := Submodule.inner_left_of_mem_orthogonal (test_mem hS hQ l ⟨hc,hf⟩) hv
    rw [inner_sub_left,ContinuousLinearMap.adjoint_inner_left,← window,
      hz k l f ⟨hc,hf⟩ hs,zero_sub,neg_eq_zero,L2.inner_def] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards [test_ae hS hQ l f] with w hw
    simp only [hw,RCLike.inner_apply,starRingEnd_apply]
    exact mul_comm _ _
  rw [he,sub_zero] at hv
  have hc : IsClosed {z : H | ⟪u,z⟫_ℂ = 0} :=
    isClosed_eq (innerSL ℂ u).continuous continuous_const
  have h : closure (J '' (futureSpace Q : Set (Lp ℂ 2 Q.toMeasure))) ⊆
      {z : H | ⟪u,z⟫_ℂ = 0} := by
    refine closure_minimal ?_ hc
    rintro _ ⟨x,hx,rfl⟩
    change ⟪u,J x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact Submodule.inner_left_of_mem_orthogonal hx hv
  rw [range_eq r] at h
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (h hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear
end
