module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Norm
public import UniqueCFT.Entropy.Kosaki.GermRecovery

/-! Projection gives a canonical lattice representative of every strong observation
along a filter with several indices at a single lattice scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory
open Recovery.Plane (Realization)
open Recovery.Plane.Hole.Reduce (view)
open Recovery.Plane.Transport (embed embedded)
open Recovery.Strong.Mesh (field)
open UniqueCFT.Entropy.Kosaki (projection_best)
open scoped Topology RealInnerProductSpace

/-- Orthogonal projection of the limit onto each physical view preserves the strong limit
after mapping the filter to lattice scales. -/
theorem observation_projection_tendsto {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {π : ℕ → Ξ → SpinConfiguration 2} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n))) (A : ℕ → Set Site)
    {l : Filter ι} {j : ι → ℕ} {W : ι → SpinConfiguration 2 → ℝ} {C : ℝ}
    (hW : ∀ p, Measurable[Recovery.Cell.information (A (j p))] (W p))
    (hC : ∀ p σ, |W p σ| ≤ C) {x : Lp ℝ 2 μ.toMeasure}
    (hx : Tendsto (fun p => ∫ ξ, (W p (π (j p) ξ) - x (g ξ))^2 ∂ρ) l (𝓝 0)) :
    Tendsto (fun n => (view (r.mesh n) (A n)).starProjection (embed r.field x))
      (Filter.map j l) (𝓝 (embed r.field x)) := by
  let X := embed r.field x
  let F (p : ι) := W p ∘ π (j p)
  have hFM (p : ι) : Measurable (F p) :=
    ((hW p).mono (Recovery.Cell.information_le _) le_rfl).comp (r.mesh (j p)).measurable
  have hF (p : ι) : MemLp (F p) 2 ρ :=
    MemLp.of_bound (hFM p).aestronglyMeasurable C (.of_forall fun ξ => by
      rw [Real.norm_eq_abs]
      exact hC p (π (j p) ξ))
  let y (p : ι) := (hF p).toLp (F p)
  have hy (p : ι) : y p ∈ view (r.mesh (j p)) (A (j p)) := by
    have hM : Measurable[(Recovery.Cell.information (A (j p))).comap (π (j p))] (F p) :=
      (hW p).comp (comap_measurable _)
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hM.stronglyMeasurable.aestronglyMeasurable.congr (hF p).coeFn_toLp.symm)
  have hcoefX : ⇑X =ᵐ[ρ] x ∘ g := embedded r.field (EventuallyEq.rfl : ⇑x =ᵐ[μ.toMeasure] ⇑x)
  have hd (p : ι) : dist (y p) X ^ 2 = ∫ ξ, (F p ξ - x (g ξ))^2 ∂ρ := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (y p) X,(hF p).coeFn_toLp,hcoefX] with ξ he h₁ h₂
    change y p ξ = F p ξ at h₁
    simp only [he,Pi.sub_apply,h₁,h₂,Function.comp_apply,Real.inner_apply,sq]
  have ht : Tendsto (fun p => dist (y p) X ^ 2) l (𝓝 0) :=
    hx.congr fun p => (hd p).symm
  have hd0 : Tendsto (fun p => dist (y p) X) l (𝓝 0) := by
    simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using ht.sqrt
  refine tendsto_map' (tendsto_iff_dist_tendsto_zero.mpr ?_)
  exact squeeze_zero (fun _ => dist_nonneg) (fun p => projection_best X (hy p)) hd0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
