module

public import ONModel3D.StatisticalMechanics.CenterPlane.Reflection
public import ONModel3D.StatisticalMechanics.CenterPlane.Geometry
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Permutation

/-! Coordinate permutation invariance of a free-cube cluster, and
transfer of a single plane marginal to all three coordinate planes.
See center-plane/diamond.md, lines 3–10. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory Filter PhaseDiagram PhaseDiagram.Quenched
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {σ : ℕ → SpinConfiguration N}

theorem permRegion_box (e : Equiv.Perm (Fin 3)) (r : ℕ) : permRegion e (box r) = box r := by
  ext x
  obtain ⟨y, rfl⟩ := (permSiteEquiv e).surjective x
  rw [permSiteEquiv_apply, mem_permRegion, Pressure.box_mem_iff, Pressure.box_mem_iff]
  refine ⟨fun h j => h (e.symm j), ?_⟩
  intro h j
  simpa only [permSite, e.symm_apply_apply] using h (e j)

private theorem weight_perm_zero (β : ℝ) (e : Equiv.Perm (Fin 3)) (Λ : Finset Site)
    (η : Pattern N (permRegion e Λ)) :
    weight β Λ 0 (η ∘ permIndex e Λ) = weight β (permRegion e Λ) 0 η := by
  let u := field Λ 0 (η ∘ permIndex e Λ)
  let v := field (permRegion e Λ) 0 η
  have h (x : Site) : u x = v (permSite e x) := by
    by_cases hx : x ∈ Λ
    · simp only [u, v, field, dite_eq_left hx, dite_eq_left ((mem_permRegion e x).mpr hx)]
      rfl
    · simp [u, v, field, mem_permRegion, hx]
  change Real.exp (β * ∑ b ∈ incidentBonds Λ, ⟪u b.1, u (target b)⟫_ℝ) =
    Real.exp (β * ∑ b ∈ incidentBonds (permRegion e Λ), ⟪v b.1, v (target b)⟫_ℝ)
  refine congrArg Real.exp (congrArg (β * ·) ?_)
  refine Finset.sum_equiv (Equiv.prodCongr (permSiteEquiv e) e) ?_ ?_
  · rintro ⟨x, j⟩
    change (x, j) ∈ incidentBonds Λ ↔ (permSite e x, e j) ∈ incidentBonds (permRegion e Λ)
    simp only [mem_incident, target, ← permSite_step, ← permSite_add, mem_permRegion]
  · rintro ⟨x, j⟩ _
    change ⟪u x, u (x + Pi.single j 1)⟫_ℝ =
      ⟪v (permSite e x), v (permSite e x + Pi.single (e j) 1)⟫_ℝ
    rw [h, h, permSite_add, permSite_step]

theorem permLaw_free_volume (β : ℝ) (e : Equiv.Perm (Fin 3)) (Λ : Finset Site)
    (τ : SpinConfiguration N) :
    permLaw e (volumeLaw β (permRegion e Λ) 0 τ) = volumeLaw β Λ 0 (permSpins e τ) := by
  apply ext_of_observe
  intro S F
  let G := (observe F).comp ⟨_, continuous_permSpins e⟩
  have hi (f : Pattern N Λ → ℝ) :
      (∫ η, f (η ∘ permIndex e Λ) ∂reference N (permRegion e Λ)) = ∫ η, f η ∂reference N Λ :=
    integral_spinProduct_reindex (permIndex e Λ) f
  rw [integral_permLaw _ _ (observe F).continuous]
  change (∫ ξ, G ξ ∂(volumeLaw β (permRegion e Λ) 0 τ).toMeasure) = _
  rw [integral_volumeLaw, integral_volumeLaw]
  unfold finiteExpectation
  dsimp only
  rw [← hi, ← hi (weight β Λ 0)]
  simp only [G, ContinuousMap.comp_apply, ContinuousMap.coe_mk, permSpins_fill, weight_perm_zero]

theorem permLaw_of_free_cluster (e : Equiv.Perm (Fin 3))
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (σ n))) :
    permLaw e μ = μ := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  refine (isClosed_eq (ProbabilityMeasure.continuous_map
    (continuous_permSpins (N := N) e)) continuous_id).mem_of_mapClusterPt
      (free_cluster_exterior hc (fun _ _ => s)) (Eventually.of_forall fun n => ?_)
  have h := permLaw_free_volume β e (box n) (fun _ => s)
  rw [permRegion_box] at h
  exact h

theorem agreesOn_plane_of_free_cluster (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (σ n)))
    {k : Fin 3} (ha : AgreesOn μ.toMeasure ν.toMeasure (plane k)) (l : Fin 3) :
    AgreesOn μ.toMeasure ν.toMeasure (plane l) := by
  let e := Equiv.swap k l
  have hμ := permLaw_of_free_cluster e hc
  have hν := hu _ (stationary_permLaw ht e) (gibbs_permLaw hg e)
  intro F hF
  rw [← hμ, ← hν, integral_permLaw _ _ F.continuous, integral_permLaw _ _ F.continuous]
  refine ha (F.comp ⟨_, continuous_permSpins e⟩) ?_
  intro ω τ he
  apply hF
  intro x hx
  apply he (permSite e x)
  change x (e.symm k) = 0
  simpa only [e, Equiv.symm_swap, Equiv.swap_apply_left] using (show x l = 0 from hx)

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
