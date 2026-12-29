module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Space

/-! Move the lattice projections on a dense set of magnetic inputs.
The predictor is applied to the actual magnetic reading first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Transport

open Critical Scaling Filter MeasureTheory
open Strong.Exterior (Cylinder)
open UniqueCFT.Entropy.Kosaki (projection_dist_le)
open scoped Topology

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {F : ℕ → Ω → Field 2}
    {D : ℕ → MeasurableSpace Ω} {J : Set.Iic (inferInstance : MeasurableSpace (Field 2))}

def tests (μ : FieldLaw 2) : Set (Lp ℝ 2 μ.toMeasure) :=
  {x | ∃ X, Cylinder Set.univ X ∧ ⇑x =ᵐ[μ.toMeasure] X}

theorem total (μ : FieldLaw 2) : Dense (tests μ) := by
  intro x
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hm := Block.Joint.full_read (Lp.stronglyMeasurable x).measurable
  obtain ⟨Y,hY,hd⟩ := Uniqueness.Rank.Radial.Wall.approximate
    (v := x) hm.stronglyMeasurable.aestronglyMeasurable hε
  exact ⟨_,⟨Y,hY,BoundedContinuousFunction.coeFn_toLp 2 μ.toMeasure ℝ Y⟩,hd⟩

theorem cylinder (r : Realization ρ ν μ π G F)
    (h : Transports ρ ν μ π G D J.val) {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ tests μ) :
    Tendsto (fun n => (record ρ (pulled_le (r.mesh n) (h.le n))).starProjection
      (embed r.field x)) atTop
      (𝓝 (embed r.field ((record μ.toMeasure h.limit).starProjection x))) := by
  obtain ⟨X,hX,hx⟩ := hx
  let u (n : ℕ) := ((r.square hX).varying n).toLp _
  have hu (n) : ⇑(u n) =ᵐ[ρ] (X ∘ F n) ∘ π n := ((r.square hX).varying n).coeFn_toLp
  have hi n := hX.memLp_comp ν (r.measurable n)
  have h₁ := (tendsto_iff hu (embedded r.field hx)).mpr (r.square hX)
  have h₂ := (tendsto_iff
    (fun n => project_sample (r.mesh n) (h.le n) (hu n) (hi n))
    (project_field r.field h.limit hx)).mpr (h.project (hX.memLp _) hi (r.square hX))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp h₁ _ (half_pos hε),
    Metric.tendsto_nhds.mp h₂ _ (half_pos hε)] with n hn hk
  let Q := record ρ (pulled_le (r.mesh n) (h.le n))
  have he := projection_dist_le Q (embed r.field x) (u n)
  rw [dist_comm (embed r.field x)] at he
  exact (dist_triangle (Q.starProjection (embed r.field x)) (Q.starProjection (u n)) (embed r.field ((record μ.toMeasure h.limit).starProjection x))).trans_lt
    ((add_lt_add (he.trans_lt hn) hk).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Transport
end
