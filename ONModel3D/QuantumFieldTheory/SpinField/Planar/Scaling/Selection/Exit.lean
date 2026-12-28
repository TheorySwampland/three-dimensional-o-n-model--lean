module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Definition
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! A first exit from a neighborhood of a subsequential limit would have
the same limiting observations as the starting point. Only the observations
need a metric. The state space need not have a countable neighborhood basis. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter
open scoped Topology

variable {w : ℕ → ℝ} {a b : ℕ → ℕ}

/-- An observable with increments controlled by the step cost has the
same limit at the far endpoint, including the step leaving the chart. -/
theorem Short.tendsto_observe {good : ℕ → Prop} (hshort : Short w good)
    (ha : Tendsto a atTop atTop) (hab : ∀ᶠ n in atTop, a n < b n)
    (hgood : ∀ᶠ n in atTop, ∀ j ∈ Finset.Ico (a n) (b n), good j)
    {f : ℕ → ℝ} {r K : ℝ} (hf : Tendsto (f ∘ a) atTop (𝓝 r))
    (hstep : ∀ᶠ n in atTop, |f (n+1) - f n| ≤ K * w n) :
    Tendsto (f ∘ b) atTop (𝓝 r) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstep
  have hcost := (hshort a b ha hab hgood).const_mul K
  rw [mul_zero] at hcost
  apply hf.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hcost
  filter_upwards [hab, ha.eventually_ge_atTop N] with n hn hNa
  rw [Finset.mul_sum]
  refine dist_le_Ico_sum_of_dist_le (f := f) hn.le ?_
  intro k hak _
  rw [dist_comm, Real.dist_eq]
  exact hN k (hNa.trans hak)

variable {X ι : Type*} [TopologicalSpace X] {Y : ℕ → X} {Q : X} {V : Set X}

/-- If visits outside a neighborhood recur arbitrarily late, take the first
such visit at or after each starting time. The interval can be empty for
early starting times outside the neighborhood. -/
private theorem first_exit (ha : Tendsto (Y ∘ a) atTop (𝓝 Q))
    (hV : V ∈ 𝓝 Q) (hout : ∃ᶠ n in atTop, Y n ∉ V) :
    ∃ b : ℕ → ℕ, (∀ n, a n ≤ b n) ∧ (∀ n, Y (b n) ∉ V) ∧
      (∀ᶠ n in atTop, a n < b n) ∧
      ∀ n, ∀ j ∈ Finset.Ico (a n) (b n), Y j ∈ V := by
  classical
  have hex (n : ℕ) : ∃ j, a n ≤ j ∧ Y j ∉ V := frequently_atTop.mp hout (a n)
  refine ⟨fun n => Nat.find (hex n), fun n => (Nat.find_spec (hex n)).1,
    fun n => (Nat.find_spec (hex n)).2, ?_, ?_⟩
  · filter_upwards [ha.eventually_mem hV] with n hn
    obtain ⟨hle, hnot⟩ := Nat.find_spec (hex n)
    exact hle.lt_of_ne fun heq => hnot (heq ▸ (show Y (a n) ∈ V from hn))
  · intro n j hj
    obtain ⟨haj, hjb⟩ := Finset.mem_Ico.mp hj
    exact Classical.byContradiction fun h => Nat.find_min (hex n) hjb ⟨haj, h⟩

/-- A realized limit distinguished from every other subsequential limit by
the observations attracts the whole sequence if late paths inside one
neighborhood have vanishing cost. The observations may depend on the mesh
index and only have to agree with the readouts in the limit. -/
theorem Short.tendsto (hshort : Short w (fun n => Y n ∈ V)) (hV : V ∈ 𝓝 Q)
    (ha : Tendsto a atTop atTop) (hYa : Tendsto (Y ∘ a) atTop (𝓝 Q))
    (compact : ∀ b : ℕ → ℕ, Tendsto b atTop atTop →
      ∃ (P : X) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (Y ∘ b ∘ σ) atTop (𝓝 P))
    (observe : ι → ℕ → ℝ) (read : ι → X → ℝ)
    (sync : ∀ (b : ℕ → ℕ) (P : X), Tendsto b atTop atTop →
      Tendsto (Y ∘ b) atTop (𝓝 P) → ∀ i, Tendsto (observe i ∘ b) atTop (𝓝 (read i P)))
    (sep : ∀ (b : ℕ → ℕ) (P : X), Tendsto b atTop atTop →
      Tendsto (Y ∘ b) atTop (𝓝 P) → (∀ i, read i P = read i Q) → P = Q)
    (speed : ∀ i, ∃ K : ℝ, ∀ᶠ n in atTop, |observe i (n+1) - observe i n| ≤ K * w n) :
    Tendsto Y atTop (𝓝 Q) := by
  by_contra h
  obtain ⟨U, hU, hout⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨b, hle, hexit, hlt, hstay⟩ :=
    first_exit hYa (inter_mem hV hU) (hout.mono fun _ hn hmem => hn hmem.2)
  have hb := tendsto_atTop_mono hle ha
  obtain ⟨P, σ, hσ, hP⟩ := compact b hb
  have hsub := hb.comp hσ.tendsto_atTop
  have hPQ : P = Q := by
    apply sep (b ∘ σ) P hsub hP
    intro i
    obtain ⟨K, hK⟩ := speed i
    have hobs := hshort.tendsto_observe ha hlt
      (Eventually.of_forall fun n j hj => (hstay n j hj).1) (sync a Q ha hYa i) hK
    exact tendsto_nhds_unique (sync (b ∘ σ) P hsub hP i) (hobs.comp hσ.tendsto_atTop)
  subst P
  obtain ⟨n, hn⟩ := (hP.eventually_mem (inter_mem hV hU)).exists
  exact hexit (σ n) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
