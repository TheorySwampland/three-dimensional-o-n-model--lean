module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Criterion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed

/-! The conformal criterion on one given lattice sequence.
The probe may be chosen before the sequence. No prior value of the
field dimension or normalization of a two-point kernel is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory

open Critical Critical.Interaction NonGaussian Scaling Scaling.Collision
open QFTInfra.Field.CorrelationFunction Filter MeasureTheory
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {η : FieldLaw 2}
    {a : ℕ → Spacing}

theorem lattice_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hu : clusterLaws ν S p = {η}) :
    HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (a j)) η := by
  have hl := full_of_subsingleton hν hS hp (by rw [hu]; exact Set.subsingleton_singleton)
    (show η ∈ clusterLaws ν S p from hu.symm ▸ Set.mem_singleton _)
  have ht := Ratio.tendsto_atBot_of_vanishing ha
  refine ⟨hl.1.comp ht, fun n f => ?_⟩
  obtain ⟨hi, hb, hm⟩ := hl.2 n f
  exact ⟨hi, fun j => hb (a j), hm.comp ht⟩

theorem patch_of_lattice (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hu : clusterLaws ν S p = {η})
    (ht : Lattice.Vanishes (fun j => law ν S (probeUnit ν S p) (a j)) p) :
    HasPatch ν S := by
  have he : η ∈ clusterLaws ν S p := by rw [hu]; exact Set.mem_singleton _
  obtain ⟨Δ, hs⟩ := Equator.Orbit.scales_of_timeAct_eq hν hS hp he fun t => by
    have hm := Equator.Orbit.timeAct_mem hν hS hp he t
    rwa [hu, Set.mem_singleton_iff] at hm
  exact ⟨η, Δ, cluster_competes hν hS hp he, hs,
    (Lattice.vanishes_iff hν hS hp he hs (lattice_limit hν hS hp ha hu)).mp ht⟩

/-- A single prescribed sequence of raw tests suffices for the full
joint conclusion, including classification in every competing unit. -/
theorem measured_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) :
    (∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ),
      IsConformalScalingLimit ν S z μ M W K Δ ∧ ClassifiesScalingLimits ν S z μ W Δ) ↔
    (∃ η, clusterLaws ν S p = {η}) ∧
      Lattice.Vanishes (fun j => law ν S (probeUnit ν S p) (a j)) p := by
  constructor
  · rintro ⟨z, μ, M, W, K, Δ, h, hc⟩
    obtain ⟨η, hu⟩ := probe_from_conformal hν hS h p hp
    have he : η ∈ clusterLaws ν S p := by rw [hu]; exact Set.mem_singleton _
    have hη := cluster_competes hν hS hp he
    have hs := (hc.dimension η hη Δ).mpr rfl
    refine ⟨⟨η, hu⟩, (Lattice.vanishes_iff hν hS hp he hs
      (lattice_limit hν hS hp ha hu)).mpr ?_⟩
    exact (Patch.of_conformal h.reconstruction.1 h.separated h.primary).multiple
      (competitors_multiple hν hS hp (h.has_full_limit p hp) η μ hη
        (FirstZero.Ball.competitor h.convergence.1 h.nondegenerate))
  · rintro ⟨⟨η, hu⟩, ht⟩
    exact (criterion hν hS p hp).mpr ⟨⟨η, hu⟩, patch_of_lattice hν hS hp ha hu ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory
