module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear.Marginal

/-! Smear a single magnetic point word and recover every vector in the magnetic sector by closure. -/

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

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {T : Equator.Rigid.Special.Axis.Probe.Traces hm}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H} {Ω : H}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] H}
    (r : Represents hS hQ T C Ω B J)

open Equator.Magnetic (kernel)
open Critical.Rotation (Positive continuous_of_gram continuous_mirrorPair)
open FirstZero.Ball (word_limit)
variable {x : Config 2 n} {y : Config 2 m}

open Stress.Multiple.Expansion.Window (Block)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror coordinateFieldMirror_reflect_apply isOpen_setOf_injective_config)
open FirstZero.Ball (integrate_limit_open)

theorem compact_moments {η c L : ℝ} (hS : IsRawField S) (hQ : Q ∈ family S)
    (hg : Growth η c L) (hη : 0 < η) (hc : 0 < c) (hL : 0 < L) :
    RepresentsCompactMoments Q (Equator.Magnetic.kernel Q) := by
  obtain ⟨_,_,_,h⟩ := hQ
  exact fun _ l _ hf => Reheat.Integral.represent h hS hg hη hc hL l hf

def weighted (J : Lp ℂ 2 Q.toMeasure →L[ℂ] H) (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (x : Config 2 n) : H := (weight f x : ℂ) • point J l x

include r

theorem integral (l : Fin n → Fin 2) (hf : probesIn f) (hs : Separate f) :
    Integrable (weighted J l f) ∧ (∫ x, weighted J l f x) ∈ cyclic C Ω B := by
  have hz (x : Config 2 n) (hx : x ∉ support f) : weighted J l f x = 0 := by
    rw [weighted,weight_zero hx,Complex.ofReal_zero,zero_smul]
  have hF : ContinuousOn (weighted J l f) (support f) :=
    (Complex.continuous_ofReal.comp (weight_continuous f)).continuousOn.smul
      ((continuous r l).mono (support_positive hf hs))
  have hi := (hF.integrableOn_compact (μ := volume) (compact_support hf.1)).integrable_of_forall_notMem_eq_zero hz
  refine ⟨hi,?_⟩
  rw [← Submodule.starProjection_eq_self_iff,← (cyclic C Ω B).starProjection.integral_comp_comm hi]
  refine integral_congr_ae (.of_forall fun x => Submodule.starProjection_eq_self_iff.mpr ?_)
  by_cases hx : x ∈ support f
  · exact Submodule.smul_mem _ _ (point_mem r l (support_positive hf hs hx))
  · rw [hz x hx]
    exact Submodule.zero_mem _

variable (hK : RepresentsCompactMoments Q (Equator.Magnetic.kernel Q))
include hK

theorem pairing (l : Fin n → Fin 2) (k : Fin m → Fin 2) (hf : probesIn f) (hg : probesIn g) :
    ⟪window J l f,window J k g⟫_ℂ =
      (integrate (marginal Q l k f) g : ℂ) := by
  have he := Block.moment_join (a := ⟨n,l,reflected f⟩) (b := ⟨m,k,g⟩)
    hK (reflected_compact hf) hg.1
  rw [window_gram r l k hf hg]
  refine congrArg Complex.ofReal (he.trans ?_)
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact mul_comm _ _

theorem test_point (l : Fin n → Fin 2) (k : Fin m → Fin 2) (hf : probesIn f)
    (hs : Separate f) (hy : Rotation.Positive 0 y) :
    ⟪window J l f,point J k y⟫_ℂ = (marginal Q l k f y : ℂ) := by
  have ht := integrate_limit_open (open_domain m) (marginal_continuous hS hQ l k hf hs)
    hy radius_tendsto (probes_bump y)
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (point_limit r k hy))
    (((Complex.continuous_ofReal.tendsto _).comp ht).congr' ?_)
  filter_upwards [interior hy] with j hj
  exact (pairing r hK l k hf hj).symm

theorem window_integral (k : Fin m → Fin 2) (hg : probesIn g) (ht : Separate g) :
    window J k g = ∫ y, weighted J k g y := by
  obtain ⟨hi,hm⟩ := integral r k hg ht
  refine sub_eq_zero.mp (annihilate r (Submodule.sub_mem _ (window_mem r k hg) hm) ?_)
  intro n l f hf hs
  rw [inner_eq_zero_symm,inner_sub_right,sub_eq_zero,pairing r hK l k hf hg,← integral_inner hi,
    integrate,← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [weighted,inner_smul_right,Complex.ofReal_mul]
  by_cases hy : y ∈ support g
  · rw [test_point r hK l k hf hs (support_positive hg ht hy)]
    exact mul_comm _ _
  · change _ * (weight g y : ℂ) = (weight g y : ℂ) * _
    rw [weight_zero hy,Complex.ofReal_zero,mul_zero,zero_mul]

/-- Positive configurations with all times distinct determine every physical magnetic vector. -/
theorem total {u : H} (hu : u ∈ cyclic C Ω B)
    (hz : ∀ p : Scalar.Probe, ⟪u,point J p.label p.position⟫_ℂ = 0) : u = 0 := by
  refine annihilate r hu fun n l f hf hs => ?_
  rw [window_integral r hK l hf hs,← integral_inner (integral r l hf hs).1]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  simp only [weighted,inner_smul_right]
  by_cases hx : x ∈ support f
  · exact mul_eq_zero_of_right _ (hz ⟨n,l,x,support_positive hf hs hx⟩)
  · simp [weight_zero hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear
end
