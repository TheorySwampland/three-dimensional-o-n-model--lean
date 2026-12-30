module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Form

/-! A magnetic vector seen from both half-spaces is recovered on
the actual plane. Approximate from the future, then project onto the
past and use the Markov identity in each row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open StatisticalMechanics CenterPlane
open Stiffness.Markov (lower upper)
open Recovery.Plane (halfSpace recordSpace future past face face_le)
open Recovery.Strong.Magnetic (info)
open Recovery.Plane.Transport
open Recovery.Plane.Contact (reached attainable_closed realizable)
open UniqueCFT.Entropy.Kosaki (projection_dist_le)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))

private theorem side_reached {D : Set (QFTInfra.Foundation.Point 2)}
    (A : Set Site)
    (hs : ∀ (F : Field 2 → ℝ), Measurable[info D] F → ∀ n,
      StronglyMeasurable[observed 2 A] (F ∘ Recovery.Strong.Mesh.field S (fun _ => z n) (a n))) :
    halfSpace μ D ≤ reached r.field (fun n => pulled_le (r.mesh n) (observed_le 2 A)) := by
  intro x hx
  refine (attainable_closed (embed r.field)
    (fun n => record ρ (pulled_le (r.mesh n) (observed_le 2 A)))).closure_subset ?_
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hm : AEStronglyMeasurable[info D] x μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hx
  obtain ⟨F, hF, hd⟩ := Uniqueness.Rank.Radial.Wall.approximate hm hε
  refine ⟨_, ?_, hd⟩
  let u n := ((r.square hF).varying n).toLp _
  have hu n : ⇑(u n) =ᵐ[ρ] ⇑F ∘ Recovery.Strong.Mesh.field S (fun _ => z n) (a n) ∘ π n :=
    ((r.square hF).varying n).coeFn_toLp
  refine ⟨u, fun n => mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_, (hs F hF.measurable n).comp_measurable (comap_measurable _), hu n⟩, ?_⟩
  exact (tendsto_iff hu (embedded r.field (BoundedContinuousFunction.coeFn_toLp 2 μ.toMeasure ℝ F))).mpr
    (r.square hF)

local notation "lo" => observed_le 2 (lower 0 0)
local notation "hi" => observed_le 2 (upper 0 0)

private theorem sampled_markov {β : Band} {p : Ξ → Config}
    (hp : MeasurePreserving p ρ (XY.freeState β).toMeasure)
    {u : Lp ℝ 2 ρ} (hu : u ∈ record ρ (pulled_le hp hi)) :
    (record ρ (pulled_le hp lo)).starProjection u =
      (record ρ (pulled_le hp face_le)).starProjection u := by
  obtain ⟨f, hf, he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
  obtain ⟨g, hg, rfl⟩ := Measurable.exists_eq_measurable_comp
    (mY := observed 2 (upper 0 0)) (f := p) hf.measurable
  have hm : MemLp g 2 (XY.freeState β).toMeasure := by
    rw [← hp.map_eq]
    exact (memLp_map_measure_iff (hg.mono hi le_rfl).aestronglyMeasurable
      hp.aemeasurable).mpr ((Lp.memLp u).ae_eq he)
  have h := Stiffness.Markov.given_lower (Surface.Plane.positive β) (Surface.Plane.phase β)
    0 0 (hm.integrable one_le_two) hg.stronglyMeasurable
  exact Lp.ext ((project_sample hp lo he hm).trans
    ((hp.quasiMeasurePreserving.ae_eq_comp h).trans (project_sample hp face_le he hm).symm))

theorem plane_recovered (hS : IsRawField S) {x : Lp ℝ 2 μ.toMeasure}
    (hx : x ∈ halfSpace μ future ⊓ halfSpace μ past) :
    x ∈ reached r.field (fun n => pulled_le (r.mesh n) face_le) := by
  obtain ⟨u, hu, ht⟩ := side_reached r (D := future) (upper 0 0)
    (fun _ hf n => Recovery.Plane.Sample.upper hS (fun _ => z n) (a n) hf) hx.1
  have ht' := realizable.mp (side_reached r (D := past) (lower 0 0)
    (fun _ hf n => Recovery.Plane.Sample.lower hS (fun _ => z n) (a n) hf) hx.2)
  let P n := record ρ (pulled_le (r.mesh n) lo)
  refine ⟨fun n => (P n).starProjection (u n), fun n => ?_, ?_⟩
  · change (record ρ (pulled_le (r.mesh n) lo)).starProjection (u n) ∈ _
    rw [sampled_markov (r.mesh n) (hu n)]
    exact Submodule.starProjection_apply_mem _ _
  · apply tendsto_of_tendsto_of_dist ht'
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_iff_dist_tendsto_zero.mp ht)
    rw [dist_comm]
    exact projection_dist_le (P n) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
