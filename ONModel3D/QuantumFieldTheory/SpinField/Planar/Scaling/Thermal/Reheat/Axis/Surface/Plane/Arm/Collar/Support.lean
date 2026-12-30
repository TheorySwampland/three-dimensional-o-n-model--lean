module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Support.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Support.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal

/-! The magnetic image consists exactly of functions supported on the event
of the thermal joint law in conditional coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane
open Hole (Reading)
open scoped Topology
open Light.Plane (nested nested_le)
open Planar.Recovery.Plane.Embedding (realVector)
open Planar.Recovery.Plane.Arm.Product (cut cut_ae)
open Planar.Recovery.Plane.Arm.Collar (projection_commute cut_symm)
open Planar.Recovery.Plane.Arm.Diagonal (op_commute)
open scoped InnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2} {β : ℕ → Length.Band}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)
    {X Y : Set ℂ} {hd : Disjoint X Y}

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "E" => LinearIsometry.comp (realize β v₀ (ht.mono_left hu)) J

include r hS hβ l in
/-- The magnetic image is preserved by every reading with a magnetic limit. -/
theorem range_reads {D : Set ℂ} {b : ℕ → Hole.Reading} {f : Field 2 → ℝ} (hb : Reads ρ π G a U D b f)
    {y : Light.Ultra.Space V Light.Wave.Layer} (hy : y ∈ (E).toLinearMap.range) :
    Magnetic.op V b y ∈ (E).toLinearMap.range := by
  obtain ⟨x,rfl⟩ := hy
  exact ⟨_,(action_along r hS hβ hu l b f hb.2.1 hb.2.2.1 hb.2.2.2 x).symm⟩

include l in
omit [IsProbabilityMeasure ρ] in
theorem range_state : Light.Ultra.vector V (Surface.state β) ∈ (E).toLinearMap.range := by
  refine ⟨Planar.Recovery.Plane.vacuum μ,?_⟩
  change realize β v₀ (ht.mono_left hu) (J (Planar.Recovery.Plane.vacuum μ)) = _
  rw [l.j_vacuum,realize_origin]

include r hS hβ l in
/-- Vectors annihilated by every reading of the vacuum annihilate the magnetic image. -/
theorem range_orthogonal {v : Light.Ultra.Space V Light.Wave.Layer}
    (h : ∀ b : ℕ → Hole.Reading, ⟪v,Magnetic.op V b (Light.Ultra.vector V (Surface.state β))⟫_ℂ = 0)
    (x : space μ) : ⟪v,E x⟫_ℂ = 0 := by
  let L : space μ →L[ℂ] ℂ := (innerSL ℂ v).comp (E).toContinuousLinearMap
  refine Planar.Recovery.Plane.Arm.Action.ext_unit L 0 (fun u hu' hbound => ?_) x
  have hx : ⇑(realVector u hu').val =ᵐ[μ.toMeasure] fun ω => (u ω : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp' u
  obtain ⟨c,hc⟩ := Opening.reading r hS hβ u hu' hbound
  have hcx := l.represented_along c (realVector u hu') hx (hc.limit.mono_left hu)
  change ⟪v,realize β v₀ (ht.mono_left hu) (J (realVector u hu'))⟫_ℂ = 0
  rw [← hcx]
  exact h c

include r hS hβ l in
/-- A function of the codes is a magnetic vector exactly when it vanishes
off the support of the true joint law. -/
theorem support (I : Joint β ρ π G a U μ V hd) (hrX : Opening.Regular ρ β μ π G a X) (hrY : Opening.Regular ρ β μ π G a Y)
    (f : I.q.space) :
    I.ι f ∈ Set.range (E) ↔ ∀ᵐ z ∂I.q.law, z ∉ I.q.event → f z = 0 := by
  have hword := fun {F H} => exists_word r hS hβ hu hrX hrY I.codes (F := F) (H := H)
  constructor
  · rintro ⟨x,hx⟩
    have hoff : cut I.q.law I.q.eventᶜ I.event_measurable.compl f = 0 := by
      apply ext_inner_left ℂ
      intro g
      rw [inner_zero_right,← cut_symm,← I.ι.inner_map_map,← hx]
      refine range_orthogonal r hS hβ hu hW ht l (fun b => ?_) x
      have hc := I.compress_cut hword (A := Magnetic.op V b)
        (fun w => ⟨op_commute V b w.b,op_commute V b w.c⟩)
        I.q.eventᶜ I.event_measurable.compl
      have hc' := congrArg (fun T => T I.root) hc.eq
      change I.compress _ (cut I.q.law _ _ I.root) = cut I.q.law _ _ (I.compress _ I.root) at hc'
      rw [I.root_off,map_zero] at hc'
      rw [← I.vacuum]
      change ⟪I.ι _,Magnetic.op V b (I.ι I.root)⟫_ℂ = 0
      rw [← I.compress_inner,cut_symm,← hc',inner_zero_right]
    have h := (cut_ae I.q.law _ I.event_measurable.compl f).symm.trans
      ((Lp.ext_iff.mp hoff).trans (Lp.coeFn_zero ℂ 2 I.q.law))
    filter_upwards [h] with z hz hoffz
    rwa [Set.indicator_of_mem (show z ∈ I.q.eventᶜ from hoffz)] at hz
  · intro hf
    let R := (E).toLinearMap.range
    have hRc : IsClosed (R : Set (Light.Ultra.Space V Light.Wave.Layer)) :=
      (E).isometry.isClosedEmbedding.isClosed_range
    have : CompleteSpace R := hRc.completeSpace_coe
    let A := R.starProjection
    have hA : IsSelfAdjoint A := isSelfAdjoint_starProjection R
    have hcomm (w : Word ρ π G a U I.codes) :
        Commute A (Magnetic.op V w.b) ∧ Commute A (Magnetic.op V w.c) :=
      ⟨projection_commute R (Magnetic.op_self V w.b)
        fun y hy => range_reads r hS hβ hu hW ht l w.reads_b hy,
        projection_commute R (Magnetic.op_self V w.c)
          fun y hy => range_reads r hS hβ hu hW ht l w.reads_c hy⟩
    have hroot : I.compress A I.root = I.root := by
      apply ext_inner_left ℂ
      intro x
      rw [I.compress_inner,show I.ι I.root = _ from I.vacuum,
        Submodule.starProjection_eq_self_iff.mpr (range_state hu hW ht l),
        ← I.vacuum]
      exact I.ι.inner_map_map x I.root
    have hfix := I.fixed (I.compress_symm hA) (fun s hs => I.compress_cut hword hcomm s hs) hroot hf
    have hin : ⟪I.ι f,A (I.ι f)⟫_ℂ = ⟪I.ι f,I.ι f⟫_ℂ := by
      rw [← I.compress_inner,hfix,I.ι.inner_map_map]
    have horth : ⟪A (I.ι f),I.ι f - A (I.ι f)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (R.sub_starProjection_mem_orthogonal _) _
        (R.starProjection_apply_mem _)
    have hz : I.ι f - A (I.ι f) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ),inner_sub_left,horth,sub_zero,inner_sub_right,hin,sub_self]
    have hmem : I.ι f ∈ R := Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hz).symm
    exact hmem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
end
