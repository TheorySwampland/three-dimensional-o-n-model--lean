module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Limit

/-! Integrating a reflected compact magnetic word gives a continuous kernel on all positive configurations. -/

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

def support (f : Fin n → RealTest) : Set (Config 2 n) :=
  {x | ∀ i, x i ∈ tsupport ⇑(f i)}

def weight (f : Fin n → RealTest) (x : Config 2 n) : ℝ := ∏ i, f i (x i)

theorem weight_continuous (f : Fin n → RealTest) : Continuous (weight f) :=
  continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)

theorem weight_zero (hx : x ∉ support f) : weight f x = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

theorem compact_support (hc : ∀ i, HasCompactSupport ⇑(f i)) : IsCompact (support f) :=
  isCompact_pi_infinite (s := fun i => tsupport ⇑(f i)) hc

theorem support_positive (hf : probesIn f) (hs : Separate f) :
    support f ⊆ {x | Rotation.Positive 0 x} := by
  intro x hx
  exact ⟨fun i => hf.2 i (hx i),fun i j he => by
    by_contra hij
    exact hs i j hij _ (hx i) _ (hx j) he⟩

theorem open_domain (n : ℕ) : IsOpen {x : Config 2 n | Rotation.Positive 0 x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change Rotation.Positive 0 x at hx
  have hc (i : Fin n) : Continuous (fun x : Config 2 n => x i 0) :=
    (continuous_apply 0).comp (continuous_apply i)
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i 0 :=
    eventually_all.mpr fun i => (isOpen_lt continuous_const (hc i)).mem_nhds (hx.1 i)
  have h₂ : ∀ᶠ y in 𝓝 x, ∀ ⦃i j⦄, y i 0 = y j 0 → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    have hn : ∀ᶠ y in 𝓝 x, y i 0 ≠ y j 0 :=
      (isOpen_ne_fun (hc i) (hc j)).mem_nhds (hx.2.ne h)
    exact hn.mono fun _ hne he => (hne he).elim
  exact h₁.and h₂

def reflected (f : Fin n → RealTest) (i : Fin n) : RealTest :=
  (coordinateFieldMirror 0).reflectTest (f i)

theorem reflected_support (f : Fin n → RealTest) (i : Fin n) :
    tsupport ⇑(reflected f i) ⊆ (coordinateFieldMirror 0).reflect ⁻¹' tsupport ⇑(f i) := by
  refine closure_minimal (fun x hx => ?_)
    ((isClosed_tsupport _).preimage (coordinateFieldMirror 0).reflect.continuous)
  refine subset_tsupport _ fun h => hx ?_
  rw [reflected,FieldMirror.reflectTest_apply,h]

theorem reflected_compact (hf : probesIn f) (i : Fin n) :
    HasCompactSupport ⇑(reflected f i) := by
  refine ((hf.1 i).image (coordinateFieldMirror 0).reflect.continuous).of_isClosed_subset
    (isClosed_tsupport _) fun x hx => ?_
  exact ⟨_,reflected_support f i hx,(coordinateFieldMirror 0).reflect_involutive x⟩

theorem reflected_join (hf : probesIn f) (hs : Separate f)
    (hx : x ∈ support (reflected f)) (hy : Rotation.Positive 0 y) : Function.Injective (Fin.append x y) := by
  let u (i) := (coordinateFieldMirror 0).reflect (x i)
  have hu : u ∈ support f := fun i => reflected_support f i (hx i)
  have hp : Rotation.Positive 0 u := support_positive hf hs hu
  have he : mirrorPair 0 u y = Fin.append x y := by
    have h : (fun i => (coordinateFieldMirror 0).reflect (u i)) = x :=
      funext fun i => (coordinateFieldMirror 0).reflect_involutive (x i)
    rw [mirrorPair,h]
  rw [← he]
  exact chart_injective (hp.pair hy)

def marginal (Q : FieldLaw 2) (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (f : Fin n → RealTest) (y : Config 2 m) :=
  integrate (fun x => Equator.Magnetic.kernel Q (n+m) (Fin.append l k) (Fin.append x y)) (reflected f)

theorem marginal_continuous (hS : IsRawField S) (hQ : Q ∈ family S)
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) (hf : probesIn f) (hs : Separate f) :
    ContinuousOn (marginal Q l k f) {y | Rotation.Positive 0 y} := by
  obtain ⟨_,_,hr⟩ := family_reconstructs hS hQ
  obtain ⟨_,hk,_⟩ := FirstZero.Ball.exists_analytic hr
  have hK := (Equator.Magnetic.represents hr.1 hk _ (Fin.append l k)).1.continuousOn
  let F (y : Config 2 m) (x : Config 2 n) :=
    Equator.Magnetic.kernel Q (n+m) (Fin.append l k) (Fin.append x y) * weight (reflected f) x
  have hc := compact_support (reflected_compact hf)
  refine continuousOn_integral_of_compact_support (f := F) hc ?_
    (fun _ _ _ hx => mul_eq_zero_of_right _ (weight_zero hx))
  intro p hp
  by_cases hx : p.2 ∈ support (reflected f)
  · have ha : Continuous fun q : Config 2 m × Config 2 n => Fin.append q.2 q.1 := by
      refine continuous_pi fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
        exact (continuous_apply j).comp continuous_snd
      · simp only [Fin.append_right]
        exact (continuous_apply j).comp continuous_fst
    have hd := hK.continuousAt ((isOpen_setOf_injective_config 2 _).mem_nhds
      (reflected_join hf hs hx hp.1))
    exact ((hd.comp (f := fun q : Config 2 m × Config 2 n => Fin.append q.2 q.1) (x := p) ha.continuousAt).mul
      ((weight_continuous _).comp continuous_snd).continuousAt).continuousWithinAt
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(hc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hx] with q hq
    exact mul_eq_zero_of_right _ (weight_zero hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear
end
