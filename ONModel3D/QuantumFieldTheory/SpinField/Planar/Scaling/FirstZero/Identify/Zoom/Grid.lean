module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Convergence.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Average

/-! Given a cluster law on meshes a, take a second cluster law on
meshes a/r. The volume factor is already in the rescaled source.
Only the ratio of field units contributes to the coefficients. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical Collision Filter MeasureTheory
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {d : Spacing} {Δ : ℝ} {μ : FieldLaw 2}

private theorem coefficient_mesh (ν : State) (hS : IsRawField S) (z : UnitFn)
    (r a : Spacing) (A : Source) (k : ℕ) :
    coefficient (law ν S z (Dilation.mesh r a)) A k =
      (((z (Dilation.mesh r a)).val / (z a).val : ℝ) : ℂ) ^ (k+k) *
        coefficient (law ν S z a) (rescale r A) k := by
  let u : UnitFn := z ∘ Dilation.mesh r
  have hm (σ : SpinConfiguration 2) (i : Fin 2) :
      magnetic ((z (Dilation.mesh r a)).val • S (Dilation.mesh r a) σ) (A i) =
        magnetic ((u a).val • S a σ) (rescale r A i) := by
    have he : S (Dilation.mesh r a) σ = r.val ^ 3 • (S a σ).comp (Dilation.pull r) :=
      ContinuousLinearMap.ext (Dilation.raw hS r a σ)
    rw [magnetic_smul, magnetic_smul, he, magnetic_smul, rescale, magnetic_smul_test]
    rfl
  have hc : coefficient (law ν S z (Dilation.mesh r a)) A k =
      coefficient (law ν S u a) (rescale r A) k := by
    simp only [coefficient,moment,law,ProbabilityMeasure.toMeasure_map]
    rw [integral_map (lattice_scaled hS z (Dilation.mesh r a)).1.aemeasurable
        (Collision.continuous_word _ _).aestronglyMeasurable,
      integral_map (lattice_scaled hS u a).1.aemeasurable
        (Collision.continuous_word _ _).aestronglyMeasurable]
    simp only [List.map_replicate,hm]
  rw [hc,law_change ν hS z u a,coefficient,coefficient,moment_map_smul,
    List.length_replicate,List.length_replicate,mul_div_assoc]
  rfl

/-- For each dilation one choice of rescaled cluster law works for all
sources and orders, without assuming the law itself is scale invariant. -/
theorem cluster_zoom (h : Regular ν (adjust d (probeUnit ν S p)) Δ) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : μ ∈ Orbit.cluster ν S p d) (r : Spacing) :
    ∃ ρ ∈ Orbit.cluster ν S p d, ∀ (A : Source) (k : ℕ),
      coefficient μ A k = ((r.val ^ (-Δ) : ℝ) : ℂ) ^ (k+k) *
        coefficient ρ (rescale r A) k := by
  obtain ⟨a,ha,hl⟩ := Orbit.realize h.free hS hp hm
  let b (j : ℕ) : Spacing := ⟨(a j).val / r.val, div_pos (a j).property r.property⟩
  have hb : Vanishing b := by
    change Tendsto (fun j => (a j).val / r.val) atTop (𝓝 0)
    simpa only [zero_div] using ha.div_const r.val
  have he (j : ℕ) : Dilation.mesh r (b j) = a j :=
    Subtype.ext (mul_div_cancel₀ _ r.property.ne')
  obtain ⟨v,ρ,hv,hρ,ht⟩ := Orbit.extract h.free hS hp d hb
  have hr := (h.ratio r).comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing (hb.subseq hv))
  refine ⟨ρ,hρ,fun A k => ?_⟩
  refine tendsto_nhds_unique_of_eventuallyEq ((coefficient_tendsto hl A k).comp hv.tendsto_atTop)
    ((hr.ofReal.pow (k+k)).mul (coefficient_tendsto ht (rescale r A) k)) ?_
  refine Eventually.of_forall fun j => ?_
  simpa only [Function.comp_apply,he] using
    coefficient_mesh ν hS (adjust d (probeUnit ν S p)) r (b (v j)) A k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
