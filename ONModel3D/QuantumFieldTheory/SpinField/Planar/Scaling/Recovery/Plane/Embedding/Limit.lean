module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Sample

/-! Convergence of complex predictions. Real and imaginary parts are
transported along the very same realizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open Critical Scaling Filter MeasureTheory Transport
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_parts realPart imagPart)
open scoped Topology ComplexInnerProductSpace

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {F : ℕ → Ω → Field 2}
    {D : ℕ → MeasurableSpace Ω} {J : Set.Iic (inferInstance : MeasurableSpace (Field 2))}
    (r : Realization ρ ν μ π G F) (h : Transports ρ ν μ π G D J.val)

theorem limit_real (x : Lp ℝ 2 μ.toMeasure) :
    Tendsto (fun n => (subspace ρ (pulled_le (r.mesh n) (h.le n))).starProjection
      (pull r.field (complexVector x))) atTop
      (𝓝 (pull r.field ((subspace μ.toMeasure h.limit).starProjection (complexVector x)))) := by
  simp only [pull_complexVector,projection_real]
  have ht := r.germ_limit (J := J) h (tendsto_const_nhds (x := embed r.field x))
  exact ((Complex.ofRealCLM.compLpL 2 ρ).continuous.tendsto _).comp ht

theorem limit_complex (x : Lp ℂ 2 μ.toMeasure) :
    Tendsto (fun n => (subspace ρ (pulled_le (r.mesh n) (h.le n))).starProjection
      (pull r.field x)) atTop
      (𝓝 (pull r.field ((subspace μ.toMeasure h.limit).starProjection x))) := by
  have ht := (limit_real (J := J) r h (realPart x)).add
    ((limit_real (J := J) r h (imagPart x)).const_smul Complex.I)
  simpa only [← map_smul,← map_add,complexVector_parts] using ht

theorem moving {u : ℕ → Lp ℂ 2 ρ} {x : Lp ℂ 2 μ.toMeasure}
    (hu : Tendsto u atTop (𝓝 (pull r.field x))) :
    Tendsto (fun n => insert (r.mesh n) (h.le n) (sample (r.mesh n) (h.le n) (u n)))
      atTop (𝓝 (pull r.field ((subspace μ.toMeasure h.limit).starProjection x))) := by
  simp only [sampled]
  apply tendsto_of_tendsto_of_dist (limit_complex (J := J) r h x)
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun n => ?_) (tendsto_iff_dist_tendsto_zero.mp hu)
  rw [dist_comm,dist_eq_norm,dist_eq_norm,← map_sub]
  exact (subspace ρ (pulled_le (r.mesh n) (h.le n))).norm_starProjection_apply_le _

theorem limit_record (x : subspace μ.toMeasure J.property) :
    Tendsto (fun n => insert (r.mesh n) (h.le n)
      (sample (r.mesh n) (h.le n) (pull r.field x.val))) atTop (𝓝 (pull r.field x.val)) := by
  have ht := moving (J := J) r h (tendsto_const_nhds (x := pull r.field x.val))
  rw [Submodule.starProjection_eq_self_iff.mpr x.property] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
