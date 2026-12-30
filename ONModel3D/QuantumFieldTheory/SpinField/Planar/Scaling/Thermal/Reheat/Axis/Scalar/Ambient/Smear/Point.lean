module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointContinuity
import Mathlib.Topology.Sequences

/-! Construct continuous magnetic point vectors with the full physical Gram kernel. -/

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

def point (J : Lp ℂ 2 Q.toMeasure →L[ℂ] H) (l : Fin n → Fin 2) (x : Config 2 n) : H :=
  limUnder atTop (fun j => window J l (probes x j))

theorem interior (hx : Rotation.Positive 0 x) : ∀ᶠ j in atTop, probesIn (probes x j) := by
  filter_upwards [eventually_all.mpr fun i => radius_tendsto.eventually_lt_const (hx.1 i)]
    with j hj
  refine ⟨fun i => (probes_bump x j i).hasCompactSupport,fun i z hz => ?_⟩
  have hs := (show tsupport ⇑(probes x j i) ⊆ Metric.closedBall (x i) (Rotation.radius j) from
    closure_minimal (probes_bump x j i).support Metric.isClosed_closedBall) hz
  have hl := (dist_le_pi_dist z (x i) 0).trans_lt ((Metric.mem_closedBall.mp hs).trans_lt (hj i))
  rw [Real.dist_eq] at hl
  change 0 < z 0
  linarith only [(abs_lt.mp hl).1]

include r

theorem gram_limit (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (hx : Rotation.Positive 0 x) (hy : Rotation.Positive 0 y) :
    Tendsto (fun p : ℕ × ℕ => ⟪window J l (probes x p.1),window J k (probes y p.2)⟫_ℂ)
      (atTop ×ˢ atTop) (𝓝 (Equator.Magnetic.kernel Q (n+m) (Fin.append l k) (mirrorPair 0 x y) : ℂ)) := by
  obtain ⟨_,_,hr⟩ := family_reconstructs hS hQ
  obtain ⟨_,hk,_⟩ := FirstZero.Ball.exists_analytic hr
  have hK := Equator.Magnetic.represents hr.1 hk
  refine tendsto_iff_seq_tendsto.mpr fun a ha => ?_
  have h₁ := (tendsto_fst.comp ha : Tendsto (fun j => (a j).1) atTop atTop)
  have h₂ := (tendsto_snd.comp ha : Tendsto (fun j => (a j).2) atTop atTop)
  have h₃ : Tendsto (fun j => max (Rotation.radius (a j).1) (Rotation.radius (a j).2)) atTop (𝓝 0) := by
    simpa only [max_self,Function.comp_apply] using! (radius_tendsto.comp h₁).max (radius_tendsto.comp h₂)
  have he := word_limit hr.1 hK (Fin.append l k) (chart_injective (hx.pair hy))
    (F := fun j => mirrorTest 0 (probes x (a j).1) (probes y (a j).2)) h₃
    (fun j => mirrorTest_bumps (probes_bump _ _) (probes_bump _ _) 0)
  refine ((Complex.continuous_ofReal.tendsto _).comp he).congr' ?_
  filter_upwards [h₁.eventually (interior hx),h₂.eventually (interior hy)] with j hj hj'
  exact (window_gram r l k hj hj').symm

theorem point_limit (l : Fin n → Fin 2) (hx : Rotation.Positive 0 x) :
    Tendsto (fun j => window J l (probes x j)) atTop (𝓝 (point J l x)) := by
  obtain ⟨v,hv,_⟩ := NonzeroQFT.exists_tendsto_of_tendsto_gram
    (v := fun j => window J l (probes x j)) (gram_limit r l l hx hx)
  exact tendsto_nhds_limUnder ⟨v,hv⟩

theorem point_mem (l : Fin n → Fin 2) (hx : Rotation.Positive 0 x) : point J l x ∈ cyclic C Ω B :=
  (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (point_limit r l hx)
    ((interior hx).mono fun _ h => window_mem r l h)

omit r [CompleteSpace H] in
private theorem common_gram {u v : ℕ → H} {a b : H} {z : ℂ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (h : Tendsto (fun p : ℕ × ℕ => ⟪u p.1,v p.2⟫_ℂ)
      (atTop ×ˢ atTop) (𝓝 z)) : ⟪a,b⟫_ℂ = z := by
  have hdiag : Tendsto (fun j : ℕ => ⟪u j,v j⟫_ℂ) atTop (𝓝 z) := by
    simpa only [Function.comp_def,id_eq] using h.comp (tendsto_id.prodMk tendsto_id)
  exact tendsto_nhds_unique (hu.inner hv) hdiag

theorem point_gram (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (hx : Rotation.Positive 0 x) (hy : Rotation.Positive 0 y) :
    ⟪point J l x,point J k y⟫_ℂ = (Equator.Magnetic.kernel Q (n+m) (Fin.append l k) (mirrorPair 0 x y) : ℂ) := by
  exact common_gram (point_limit r l hx) (point_limit r k hy) (gram_limit r l k hx hy)

theorem continuous (l : Fin n → Fin 2) :
    ContinuousOn (point J l) {x | Rotation.Positive 0 x} := by
  obtain ⟨_,_,hr⟩ := family_reconstructs hS hQ
  obtain ⟨_,hk,_⟩ := FirstZero.Ball.exists_analytic hr
  have hK := Equator.Magnetic.represents hr.1 hk
  have hs : Set.MapsTo (fun p : Config 2 n × Config 2 n => mirrorPair 0 p.1 p.2)
      ({x | Rotation.Positive 0 x} ×ˢ {y | Rotation.Positive 0 y}) {z | Function.Injective z} :=
    fun _ hxy => chart_injective (Rotation.Positive.pair hxy.1 hxy.2)
  apply continuous_of_gram
  refine (Complex.continuous_ofReal.comp_continuousOn
    ((hK _ (Fin.append l l)).1.continuousOn.comp (continuous_mirrorPair 0).continuousOn hs)).congr ?_
  exact fun _ hxy => point_gram r l l hxy.1 hxy.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear
end
