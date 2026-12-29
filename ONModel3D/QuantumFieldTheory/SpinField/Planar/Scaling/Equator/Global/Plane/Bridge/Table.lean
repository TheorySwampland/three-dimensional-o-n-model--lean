module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event
public import Mathlib.Probability.Martingale.Convergence

/-! # Finite subalgebras for a growing exterior record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Bits

/-- The observations determined by exactly the sites and digits in s. -/
@[instance_reducible] def table (s : Finset Bit) : MeasurableSpace Config where
  MeasurableSet' E := MeasurableSet E ∧ ∀ σ τ : Config,
    (∀ i ∈ s, word σ i = word τ i) → (σ ∈ E ↔ τ ∈ E)
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩
  measurableSet_compl _ h := ⟨h.1.compl,fun σ τ he => not_congr (h.2 σ τ he)⟩
  measurableSet_iUnion _ h := by
    refine ⟨MeasurableSet.iUnion fun i => (h i).1,fun σ τ he => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun i => (h i).2 σ τ he

theorem table_le (s : Finset Bit) : table s ≤ (inferInstance : MeasurableSpace Config) :=
  fun _ h => h.1

theorem mono (h : s ⊆ t) : table s ≤ table t :=
  fun _ hm => ⟨hm.1,fun σ τ he => hm.2 σ τ fun i hi => he i (h hi)⟩

theorem table_plane (s : Finset Bit) : table s ≤ observed 2 (level 0 0) :=
  fun _ hm => ⟨hm.1,fun σ τ he => hm.2 σ τ fun i _ => by
    rw [word,word,he (place i.1) (place_zero i.1)]⟩

theorem hit_table (x : Row s) : MeasurableSet[table s] (hit x) := by
  refine ⟨measurable_hit _,fun σ τ h => ?_⟩
  rw [hit_iff,hit_iff]
  exact forall_congr' fun i => by rw [h _ i.property]

theorem combined (x : Row s) (z : Row t) :
    MeasurableSet[table (s ∪ t)] (hit x ∩ hit z) :=
  (show MeasurableSet[table (s ∪ t)] (hit x) from
    mono Finset.subset_union_left _ (hit_table x)).inter
      (mono Finset.subset_union_right _ (hit_table z))

theorem determined {f : Config → ℝ} (hf : Measurable[table (s ∪ t)] f)
    (x : Row s) (z : Row t) (σ τ : Config)
    (hσ : σ ∈ hit x ∩ hit z) (hτ : τ ∈ hit x ∩ hit z) : f σ = f τ := by
  have hd : MeasurableSet[table (s ∪ t)] (f ⁻¹' {f τ}) := hf (measurableSet_singleton _)
  refine (hd.2 σ τ ?_).mpr rfl
  intro i hi
  rcases Finset.mem_union.mp hi with hi|hi
  · exact (hit_iff.mp hσ.1 ⟨i,hi⟩).trans (hit_iff.mp hτ.1 ⟨i,hi⟩).symm
  exact (hit_iff.mp hσ.2 ⟨i,hi⟩).trans (hit_iff.mp hτ.2 ⟨i,hi⟩).symm

variable {p : ℕ → Finset Bit}

def chain (s : Finset Bit) (hp : Monotone p) :
    Filtration ℕ (inferInstance : MeasurableSpace Config) where
  seq n := table (s ∪ (p n \ s))
  mono' _ _ h := mono (Finset.union_subset_union (Finset.Subset.refl _)
    (sdiff_le_sdiff_right (hp h)))
  le' _ := table_le _

end Bits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
