module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Choose

/-! Sequential extraction at real logarithmic times. The state space
need not be first countable. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- All cluster points are realized on one trajectory and any
diverging sequence of real times admits an extraction. -/
structure Trajectory (Y : ℝ → X) (K : Set X) : Prop where
  mem : ∀ P, P ∈ K ↔ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (Y ∘ t) atTop (𝓝 P)
  compact : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∃ (k : ℕ → ℕ) (P : X), StrictMono k ∧ Tendsto (Y ∘ t ∘ k) atTop (𝓝 P)

variable {Y : ℝ → X} {K O : Set X} {s t : ℕ → ℝ}

namespace Trajectory

theorem extract (h : Trajectory Y K) (ht : Tendsto t atTop atTop) :
    ∃ P ∈ K, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (Y ∘ t ∘ k) atTop (𝓝 P) := by
  obtain ⟨k, P, hk, hP⟩ := h.compact t ht
  exact ⟨P, (h.mem P).mpr ⟨t ∘ k, ht.comp hk.tendsto_atTop, hP⟩, k, hk, hP⟩

theorem nonempty (h : Trajectory Y K) : K.Nonempty := by
  obtain ⟨P, hP, _⟩ := h.extract (tendsto_natCast_atTop_atTop (R := ℝ))
  exact ⟨P, hP⟩

/-- The two inner endpoints use the same subsequence of outer intervals. -/
theorem pair (h : Trajectory Y K) (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop) :
    ∃ P ∈ K, ∃ Q ∈ K, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (Y ∘ s ∘ k) atTop (𝓝 P) ∧ Tendsto (Y ∘ t ∘ k) atTop (𝓝 Q) := by
  obtain ⟨P, hP, i, hi, hsP⟩ := h.extract hs
  obtain ⟨Q, hQ, j, hj, htQ⟩ := h.extract (ht.comp hi.tendsto_atTop)
  exact ⟨P, hP, Q, hQ, i ∘ j, hi.comp hj, hsP.comp hj.tendsto_atTop, htQ⟩

/-- Once the cluster set lies in the interior of a region, the entire
real-time tail lies there. -/
theorem eventually_mem (h : Trajectory Y K) (hO : ∀ P ∈ K, O ∈ 𝓝 P) :
    ∀ᶠ t in atTop, Y t ∈ O := by
  by_contra hn
  have hb : ∃ᶠ t in atTop, Y t ∉ O := not_eventually.mp hn
  choose t ht hnot using fun n : ℕ => frequently_atTop.mp hb (n : ℝ)
  obtain ⟨P, hP, k, _, hk⟩ := h.extract (tendsto_atTop_mono ht tendsto_natCast_atTop_atTop)
  obtain ⟨i, hi⟩ := (hk.eventually_mem (hO P hP)).exists
  exact hnot (k i) hi

end Trajectory

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
