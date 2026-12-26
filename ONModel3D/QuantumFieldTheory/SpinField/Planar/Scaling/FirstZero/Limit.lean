module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Entire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Mixed-moment convergence gives convergence of the first parameter,
even when the limiting generating function has no zeros. The local
test makes the reading common to every weak cluster point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical NonGaussian Collision Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
  {D : Set (Point 2)} {A B : Source} {ε : ℝ}

theorem first_tendsto {ι : Type} {L : Filter ι} [L.NeBot] {X : ι → FieldLaw 2}
    (hx : ∀ i, RegularLaw (X i)) (hl : HasFieldLimit L X μ) (ha : Valid A) :
    Tendsto (fun i => first (X i) A) L (𝓝 (first μ A)) :=
  leading_tendsto (generator_tendsto hx hl ha)
    (Eventually.of_forall fun i => generator_entire (hx i) ha)
    (generator_entire (RegularLaw.of_limit hx hl) ha) (by simp)
    (Eventually.of_forall fun i => generator_axis (hx i) ha)

theorem parameter_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ) (ha : Valid A) :
    Tendsto (parameter ν S p A) atBot (𝓝 (first μ A)) :=
  first_tendsto (law_regular hν hS _) hl ha

/-- Necessity holds for every increment, regardless of its size. -/
theorem local_of_full (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : SupportedIn D A) (hu : HasFullLimit ν S) :
    LocalConvergence ν S p D A := by
  obtain ⟨μ, hl, _⟩ := full_probe_limit hν hS hp hu
  exact ⟨1, one_pos, fun B hb _ => ⟨first μ (A + B),
    parameter_tendsto hν hS hl (ha.add hb).valid⟩⟩

theorem first_eq_of_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : μ ∈ clusterLaws ν S p) (ha : Valid A) {t : ℝ}
    (ht : Tendsto (parameter ν S p A) atBot (𝓝 t)) : first μ A = t := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨a, hv, hw⟩ := hm
  obtain ⟨k, η, hk, hl, _⟩ := probe_extract hν hS hp hv
  have he : η = μ := tendsto_nhds_unique hl.1 (hw.comp hk.tendsto_atTop)
  subst η
  exact tendsto_nhds_unique
    (first_tendsto (fun j => law_regular hν hS _ (a (k j))) hl ha)
    (ht.comp (Ratio.tendsto_atBot_of_vanishing (hv.subseq hk)))

theorem supported_of_patch (ha : SupportedIn D A) (hb : B ∈ patch D A ε) :
    SupportedIn D B := by
  obtain ⟨C, hc, _, rfl⟩ := hb
  exact ha.add hc

theorem local_iff_common (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : SupportedIn D A) :
    LocalConvergence ν S p D A ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ B ∈ patch D A ε, ∀ μ ∈ clusterLaws ν S p,
        ∀ η ∈ clusterLaws ν S p, first μ B = first η B := by
  constructor
  · rintro ⟨ε, he, h⟩
    refine ⟨ε, he, ?_⟩
    rintro _ ⟨B, hb, hs, rfl⟩ μ hm η hη
    obtain ⟨t, ht⟩ := h B hb hs
    exact (first_eq_of_cluster hν hS hp hm (ha.add hb).valid ht).trans
      (first_eq_of_cluster hν hS hp hη (ha.add hb).valid ht).symm
  · rintro ⟨ε, he, h⟩
    obtain ⟨μ, hm⟩ := cluster_nonempty hν hS hp
    refine ⟨ε, he, fun B hb hs => ⟨first μ (A+B), tendsto_of_subseq_tendsto ?_⟩⟩
    intro a ha'
    have hv : Vanishing a := tendsto_spacing_zero.comp ha'
    obtain ⟨k, η, hk, hl, _⟩ := probe_extract hν hS hp hv
    rw [h _ ⟨B,hb,hs,rfl⟩ _ hm η ⟨a ∘ k, hv.subseq hk, hl.1⟩]
    exact ⟨k, first_tendsto (fun j => law_regular hν hS _ (a (k j))) hl (ha.add hb).valid⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
