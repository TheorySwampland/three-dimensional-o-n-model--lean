module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source

/-! Identify the continuous nonnegative response on the full cluster set using sequences of actual visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed.Construction.Mesh
open Selection
open Speed (spacing)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {R : FieldLaw 2 → ℝ} {X : ℝ → ℝ}

/-- A reading which follows every sequence realizing a law is continuous on the cluster set. -/
theorem continuous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0)
    (h : ∀ {Q : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
      Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q) →
      Tendsto (X ∘ t) atTop (𝓝 (R Q))) :
    ContinuousOn R (clusterLaws ν S p) := by
  let F (_ : Spacing) := R
  let G (_ : Spacing) (a : Spacing) := X (-Real.log a.val)
  have hc : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ clusterLaws ν S p) := by
    apply Orbit.continuousOn_of_moving hν hS hp G
    intro a u r Q ha hl _
    apply h (Speed.tendsto_neg_log ha)
    simpa only [Function.comp_def,Speed.spacing_neg_log] using hl
  let b : Spacing := ⟨1,one_pos⟩
  exact hc.comp (continuous_const (y := b) |>.prodMk continuous_id).continuousOn
    (fun _ hz => ⟨Set.mem_univ _,hz⟩)

theorem detects (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : ∀ᶠ t in atTop, 0 ≤ X t)
    (h : ∀ {Q : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
      Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q) →
      Tendsto (X ∘ t) atTop (𝓝 (R Q)))
    (hz : ∀ {Q : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
      Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q) →
      (Tendsto (X ∘ t) atTop (𝓝 0) ↔ Q ∈ primaryLaws ν S p)) :
    ContinuousOn R (clusterLaws ν S p) ∧ ∀ Q ∈ clusterLaws ν S p,
      0 ≤ R Q ∧ (R Q = 0 ↔ Q ∈ primaryLaws ν S p) := by
  refine ⟨continuous hν hS hp h,?_⟩
  intro Q hQ
  obtain ⟨t,ht,hl⟩ := Observation.realization hQ
  have hc := h ht hl
  refine ⟨ge_of_tendsto hc (ht.eventually hn),?_⟩
  rw [← hz ht hl]
  exact ⟨fun he => he ▸ hc,fun hv => tendsto_nhds_unique hc hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
