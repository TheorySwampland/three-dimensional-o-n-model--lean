module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Prediction

/-! The complex lattice embedding of a bounded real magnetic reading
has bounded real representatives at every scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open Transport
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)
open Separation.Transfer (Square)
open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light.Ultra (sections vector inner_vector)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))


abbrev realVector (h : Lp ℝ 2 μ.toMeasure)
    (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) : space μ :=
  ⟨complexVector h,complexVector_mem hh⟩

omit [IsProbabilityMeasure ρ] in
theorem inserted_real (h : Lp ℝ 2 μ.toMeasure)
    (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) (n : ℕ) :
    insert (r.mesh n) face_le ((lattice r (realVector h hh)).val n) =
      complexVector ((record ρ (pulled_le (r.mesh n) face_le)).starProjection (embed r.field h)) := by
  rw [lattice_apply,sampled]
  change (subspace ρ (pulled_le (r.mesh n) face_le)).starProjection
    (pull r.field (complexVector h)) = _
  rw [pull_complexVector,projection_real]

include hν hS ha hl hn in
theorem lattice_real (h : Lp ℝ 2 μ.toMeasure) (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ C) :
    ∃ W : ℕ → SpinConfiguration 2 → ℝ, (∀ n, Measurable[face] (W n)) ∧
      (∀ n σ, |W n σ| ≤ C) ∧
      (∀ n, (fun σ => (W n σ : ℂ)) =ᵐ[ν.toMeasure] ⇑((lattice r (realVector h hh)).val n).val) ∧
      Square ρ (fun n => W n ∘ π n) (⇑h ∘ G) := by
  have hb' : ∀ᵐ ξ ∂ρ, |embed r.field h ξ| ≤ C := by
    filter_upwards [Lp.coeFn_compMeasurePreserving h r.field,
      r.field.quasiMeasurePreserving.ae hb] with ξ he hi
    rw [show embed r.field h ξ = _ from he]
    exact hi
  choose W hw hW he using fun n => Contact.bounded_realization (r.mesh n) face_le hc hb'
  refine ⟨W,hw,hW,?_,?_⟩
  · intro n
    have hm : MemLp (W n) 2 ν.toMeasure :=
      MemLp.of_bound ((hw n).mono face_le le_rfl).aestronglyMeasurable C
        (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hW n σ))
    let v := hm.toLp _
    have hp : (record ρ (pulled_le (r.mesh n) face_le)).starProjection (embed r.field h) =
        embed (r.mesh n) v :=
      Lp.ext ((he n).trans (embedded (r.mesh n) hm.coeFn_toLp).symm)
    have hv : ((lattice r (realVector h hh)).val n).val = complexVector v := by
      apply (pull (r.mesh n)).injective
      rw [pull_complexVector,← hp]
      exact inserted_real r h hh n
    rw [hv]
    exact ((Complex.ofRealCLM.coeFn_compLp' v).trans
      (hm.coeFn_toLp.fun_comp Complex.ofRealCLM)).symm
  · refine (Transport.tendsto_iff he (Lp.coeFn_compMeasurePreserving h r.field)).mp ?_
    have ht := r.germ_limit (J := ⟨zeroRecord,zeroRecord_le⟩) (r.plane hν hS ha hl hn)
      (tendsto_const_nhds (x := embed r.field h))
    rw [Submodule.starProjection_eq_self_iff.mpr hh] at ht
    exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
