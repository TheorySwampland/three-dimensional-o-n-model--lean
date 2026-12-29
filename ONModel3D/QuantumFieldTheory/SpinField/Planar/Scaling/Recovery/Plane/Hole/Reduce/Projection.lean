module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Transfer

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce

open Filter MeasureTheory Transport StatisticalMechanics
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {π : ℕ → Ξ → SpinConfiguration 2}
    (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure)

omit [IsProbabilityMeasure ρ] in
theorem converge {U : Filter ℕ} {x : Lp ℝ 2 ρ} {z y : ℕ → Lp ℝ 2 ρ} {A : ℕ → Set Site}
    (hz : Tendsto z U (𝓝 x)) (hy : Tendsto y U (𝓝 x))
    (ha : ∀ i, y i ∈ view (hπ i) (A i)) :
    Tendsto (fun i => (view (hπ i) (A i)).starProjection (z i)) U (𝓝 x) := by
  have hd := (hz.dist hy).add (hy.dist (tendsto_const_nhds (x := x)))
  rw [dist_self,zero_add] at hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hd
  refine (dist_triangle _ (y i) x).trans (add_le_add ?_ le_rfl)
  have h := (view (hπ i) (A i)).norm_starProjection_apply_le (z i - y i)
  rw [map_sub,Submodule.starProjection_eq_self_iff.mpr (ha i)] at h
  simpa only [dist_eq_norm] using h

/-- The small record stays fixed while the larger record and the
accuracy of its prediction may be chosen for each tolerance. -/
theorem project {U : Filter ℕ} {x : Lp ℝ 2 ρ} {z : ℕ → Lp ℝ 2 ρ}
    {F : ℕ → SpinConfiguration 2 → ℝ} (B : ℕ → Set Site)
    (hf : ∀ i, MemLp (F i) 2 ν.toMeasure)
    (he : ∀ i, ⇑(z i) =ᵐ[ρ] F i ∘ π i)
    (hz : Tendsto z U (𝓝 x))
    (hg : ∀ ε : ℝ, 0 < ε → ∃ A : ℕ → Set Site,
      (∃ y : ℕ → Lp ℝ 2 ρ, (∀ i, y i ∈ view (hπ i) (A i)) ∧ Tendsto y U (𝓝 x)) ∧
      ∀ᶠ i in U, (∫ σ, (ν.toMeasure[F i | Cell.information (A i)] σ -
        ν.toMeasure[F i | Cell.information (B i)] σ)^2 ∂ν.toMeasure) ≤ ε) :
    ∃ y : ℕ → Lp ℝ 2 ρ, (∀ i, y i ∈ view (hπ i) (B i)) ∧ Tendsto y U (𝓝 x) := by
  refine ⟨fun i => (view (hπ i) (B i)).starProjection (z i),
    fun i => Submodule.starProjection_apply_mem _ _,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨A,⟨y,ha,hy⟩,hA⟩ := hg _ (sq_pos_of_pos (half_pos hε))
  have ht := converge hπ hz hy ha
  filter_upwards [hA,Metric.tendsto_nhds.mp ht _ (half_pos hε)] with i hi hix
  rw [← prediction_gap (hπ i) (hf i) (he i)] at hi
  have hd := (sq_le_sq₀ dist_nonneg (half_pos hε).le).mp hi
  rw [dist_comm] at hd
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt hd hix).trans_eq
    (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce
end
