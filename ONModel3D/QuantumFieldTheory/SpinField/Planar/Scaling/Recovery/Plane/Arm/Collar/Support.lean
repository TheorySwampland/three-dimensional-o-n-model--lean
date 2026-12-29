module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Support.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Along
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal

/-! Among the functions of the two conditional records, the magnetic
vectors are exactly those supported on the event of the true law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le realize)
open Recovery.Plane.Embedding (j j_vacuum j_realize realVector)
open Product (cut cut_ae)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y : Set ℂ} {hd : Disjoint X Y}

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "E" => LinearIsometry.comp (realize hν v₀ (ht.mono_left hu)) (j r hν hS ha hl hn hu v₀ ht he)

/-- The magnetic image is preserved by every reading with a magnetic limit. -/
theorem range_reads {D : Set ℂ} {b : ℕ → Hole.Reading} {f : Field 2 → ℝ} (hb : Reads ρ π G a U D b f)
    {y : Light.Ultra.Space V Light.Wave.Layer} (hy : y ∈ (E).toLinearMap.range) :
    Magnetic.op V b y ∈ (E).toLinearMap.range := by
  obtain ⟨x,rfl⟩ := hy
  exact ⟨_,(action_along r hν hS ha hl hn hu v₀ ht he b f hb.2.1 hb.2.2.1 hb.2.2.2 x).symm⟩

theorem range_state : Light.Ultra.vector V Light.Wave.state ∈ (E).toLinearMap.range := by
  refine ⟨vacuum μ,?_⟩
  change realize hν v₀ (ht.mono_left hu) (j r hν hS ha hl hn hu v₀ ht he (vacuum μ)) = _
  rw [j_vacuum,Light.Plane.realize_origin]

/-- Vectors annihilated by every reading of the vacuum annihilate the magnetic image. -/
theorem range_orthogonal {v : Light.Ultra.Space V Light.Wave.Layer}
    (h : ∀ b : ℕ → Hole.Reading, ⟪v,Magnetic.op V b (Light.Ultra.vector V Light.Wave.state)⟫_ℂ = 0)
    (x : space μ) : ⟪v,E x⟫_ℂ = 0 := by
  let L : space μ →L[ℂ] ℂ := (innerSL ℂ v).comp (E).toContinuousLinearMap
  refine Action.ext_unit L 0 (fun u hu' hbound => ?_) x
  have hx : ⇑(realVector u hu').val =ᵐ[μ.toMeasure] fun ω => (u ω : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp' u
  obtain ⟨c,hc⟩ := Action.reading r hν hS ha hl hn u hu' hbound
  have hcx := Action.represented_along r hν hS ha hl hn hu v₀ c (realVector u hu') hx
    (hc.limit.mono_left hu)
  change ⟪v,realize hν v₀ (ht.mono_left hu) (j r hν hS ha hl hn hu v₀ ht he (realVector u hu'))⟫_ℂ = 0
  rw [j_realize,← hcx,← Hole.Reading.multiplier_state c V]
  exact h c

/-- A function of the codes is a magnetic vector exactly when it vanishes
off the support of the true joint law. -/
theorem support (J : Joint ρ π G a U μ V hd) (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y)
    (f : J.q.space) :
    J.ι f ∈ Set.range (E) ↔ ∀ᵐ z ∂J.q.law, z ∉ J.q.event → f z = 0 := by
  have hword := fun {F H} => exists_word r hν hS ha hl hn hu hrX hrY J.codes (F := F) (H := H)
  constructor
  · rintro ⟨x,hx⟩
    have hoff : cut J.q.law J.q.eventᶜ J.event_measurable.compl f = 0 := by
      apply ext_inner_left ℂ
      intro g
      rw [inner_zero_right,← cut_symm,← J.ι.inner_map_map,← hx]
      refine range_orthogonal r hν hS ha hl hn hu hW ht he (fun b => ?_) x
      have hc := J.compress_cut hword (A := Magnetic.op V b)
        (fun w => ⟨Diagonal.op_commute V b w.b,Diagonal.op_commute V b w.c⟩)
        J.q.eventᶜ J.event_measurable.compl
      have hc' := congrArg (fun T => T J.root) hc.eq
      change J.compress _ (cut J.q.law _ _ J.root) = cut J.q.law _ _ (J.compress _ J.root) at hc'
      rw [J.root_off,map_zero] at hc'
      rw [← J.vacuum]
      change ⟪J.ι _,Magnetic.op V b (J.ι J.root)⟫_ℂ = 0
      rw [← J.compress_inner,cut_symm,← hc',inner_zero_right]
    have h := (cut_ae J.q.law _ J.event_measurable.compl f).symm.trans
      ((Lp.ext_iff.mp hoff).trans (Lp.coeFn_zero ℂ 2 J.q.law))
    filter_upwards [h] with z hz hoffz
    rwa [Set.indicator_of_mem (show z ∈ J.q.eventᶜ from hoffz)] at hz
  · intro hf
    let R := (E).toLinearMap.range
    have hRc : IsClosed (R : Set (Light.Ultra.Space V Light.Wave.Layer)) :=
      (E).isometry.isClosedEmbedding.isClosed_range
    have : CompleteSpace R := hRc.completeSpace_coe
    let A := R.starProjection
    have hA : IsSelfAdjoint A := isSelfAdjoint_starProjection R
    have hcomm (w : Word ρ π G a U J.codes) :
        Commute A (Magnetic.op V w.b) ∧ Commute A (Magnetic.op V w.c) :=
      ⟨projection_commute R (Magnetic.op_self V w.b)
        fun y hy => range_reads r hν hS ha hl hn hu hW ht he w.reads_b hy,
        projection_commute R (Magnetic.op_self V w.c)
          fun y hy => range_reads r hν hS ha hl hn hu hW ht he w.reads_c hy⟩
    have hroot : J.compress A J.root = J.root := by
      apply ext_inner_left ℂ
      intro x
      rw [J.compress_inner,show J.ι J.root = _ from J.vacuum,
        Submodule.starProjection_eq_self_iff.mpr (range_state r hν hS ha hl hn hu hW ht he),
        ← J.vacuum]
      exact J.ι.inner_map_map x J.root
    have hfix := J.fixed (J.compress_symm hA) (fun s hs => J.compress_cut hword hcomm s hs) hroot hf
    have hin : ⟪J.ι f,A (J.ι f)⟫_ℂ = ⟪J.ι f,J.ι f⟫_ℂ := by
      rw [← J.compress_inner,hfix,J.ι.inner_map_map]
    have horth : ⟪A (J.ι f),J.ι f - A (J.ι f)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (R.sub_starProjection_mem_orthogonal _) _
        (R.starProjection_apply_mem _)
    have hz : J.ι f - A (J.ι f) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ),inner_sub_left,horth,sub_zero,inner_sub_right,hin,sub_self]
    have hmem : J.ι f ∈ R := Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hz).symm
    exact hmem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
