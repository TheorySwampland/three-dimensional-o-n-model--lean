module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Count
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The sum over all orders of the copies on both sides of their label tends to the number of
the orders within the scales, the constant of the chain in lemma four of decay-vanish.md,
section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X ι V T : Type*} [MeasurableSpace X] [LinearOrder ι] [DecidableEq V] {μ : Measure X}
  {s : V → ι} {n : ℕ}

/-- The sum of the chains over all orders of `A`. -/
def shuffle (μ : Measure X) (k : ι → X → X → ℝ≥0∞) (s : V → ι) (A : Finset V) (F : X → ℝ≥0∞) (x : X) :
    ℝ≥0∞ := ∑ l ∈ tours A.card A, chain μ k (l.map s) F x

variable {k : T → ι → X → X → ℝ≥0∞} {e : T → ℝ≥0∞} {F F' : T → X → ℝ≥0∞} {x : T → X}
  {tube ball : T → ι → Set X} {core : T → ℕ → ι → Set X} {L : Filter T} {F₀ F₀' : ℝ≥0∞}
  {m M m' M' : T → ℝ≥0∞}

/-- One side of the label. -/
theorem shuffle_tendsto (h : ∀ t, Nested μ (k t) (tube t) (core t) (ball t) (e t) n)
    (hcore : ∀ t j i, core t j i ⊆ tube t i) (hx : ∀ t, ∀ j ≤ n, ∀ i, x t ∈ core t j i)
    (he : Tendsto e L (𝓝 0)) (hF₀ : F₀ ≠ ∞) (hm : Tendsto m L (𝓝 F₀)) (hM : Tendsto M L (𝓝 F₀))
    (hbase : ∀ t, m t ≤ F t (x t)) (hlow : ∀ t i, ∀ u ∈ tube t i, m t ≤ F t u) (hhigh : ∀ t u, F t u ≤ M t) {A : Finset V}
    (hA : A.card ≤ n) : Tendsto (fun t => shuffle μ (k t) s A (F t) (x t)) L (𝓝 (orders s A * F₀)) := by
  set a := A.card with ha
  have hone : Tendsto (fun t => (1 + e t) ^ a) L (𝓝 1) := by
    have h1 := ENNReal.Tendsto.pow (n := a) (tendsto_const_nhds.add he (a := (1 : ℝ≥0∞)))
    simpa using h1
  have hlen {l : List V} (hl : l ∈ tours a A) : (l.map s).length = a := by
    rw [List.length_map, (mem_tours rfl hl).1]
  -- the upper bound
  have hup (t : T) : shuffle μ (k t) s A (F t) (x t) ≤ orders s A * ((1 + e t) ^ a * M t) +
      (tours a A).card * (2 * e t * ((1 + e t) ^ a * M t)) := by
    rw [shuffle, ← Finset.sum_filter_add_sum_filter_not _ fun l => (l.map s).IsChain (· ≥ ·),
      ← card_sorted a A rfl]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_sum fun l hl => (chain_le (h t) (hhigh t) (l.map s) (x t)).trans_eq
        (by rw [hlen (Finset.mem_filter.mp hl).1])).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    · refine (Finset.sum_le_sum fun l hl => (chain_small (h t) (hhigh t) (l.map s)
        (Finset.mem_filter.mp hl).2 (x t)).trans_eq (by rw [hlen (Finset.mem_filter.mp hl).1])).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) _
  -- the lower bound
  have hdown (t : T) : orders s A * m t - orders s A * (a * e t * (1 + e t) ^ a * m t) ≤
      shuffle μ (k t) s A (F t) (x t) := by
    rw [tsub_le_iff_right, shuffle, ← card_sorted a A rfl]
    calc ((Finset.card _ : ℕ) : ℝ≥0∞) * m t = ∑ _l ∈ (tours a A).filter fun l => (l.map s).IsChain (· ≥ ·),
          m t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ l ∈ (tours a A).filter fun l => (l.map s).IsChain (· ≥ ·),
            (chain μ (k t) (l.map s) (F t) (x t) + a * e t * (1 + e t) ^ a * m t) := by
          refine Finset.sum_le_sum fun l hl => ?_
          obtain ⟨hl, hs⟩ := Finset.mem_filter.mp hl
          have hl' := hlen hl
          match hls : l.map s, hs, hl' with
          | [], _, hl' =>
            rw [chain]
            exact le_add_right (hbase t)
          | i :: r, hs, hl' =>
            have h1 := chain_ge (h t) (hlow t) (hcore t) (i :: r) i
              (List.isChain_cons_cons.mpr ⟨le_rfl, hs⟩) (by omega) (x t) (hx t _ (by omega) i)
            rwa [hl'] at h1
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          exact add_le_add (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) le_rfl
  have hN : ((orders s A : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hdown hup
  · have h1 : Tendsto (fun t => a * e t * (1 + e t) ^ a * m t) L (𝓝 (a * 0 * 1 * F₀)) :=
      ENNReal.Tendsto.mul (ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul he (.inr
        (ENNReal.natCast_ne_top _))) (.inr ENNReal.one_ne_top) hone (.inr (by simp)))
        (.inr hF₀) hm (.inr (by simp))
    have h2 := ENNReal.Tendsto.sub (ENNReal.Tendsto.const_mul hm (.inr hN))
      (ENNReal.Tendsto.const_mul h1 (.inr hN)) (.inl (ENNReal.mul_ne_top hN hF₀))
    simpa using h2
  · have h1 : Tendsto (fun t => (1 + e t) ^ a * M t) L (𝓝 (1 * F₀)) :=
      ENNReal.Tendsto.mul hone (.inl one_ne_zero) hM (.inr ENNReal.one_ne_top)
    have h2 : Tendsto (fun t => 2 * e t * ((1 + e t) ^ a * M t)) L (𝓝 (2 * 0 * (1 * F₀))) :=
      ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul he (.inr (by simp))) (.inr (by simpa using hF₀))
        h1 (.inr (by simp))
    have h3 := (ENNReal.Tendsto.const_mul h1 (.inr hN)).add (ENNReal.Tendsto.const_mul h2
      (.inr (ENNReal.natCast_ne_top (tours a A).card)))
    simpa using h3

/-- The sum over all orders on both sides of the label. -/
theorem total_tendsto (h : ∀ t, Nested μ (k t) (tube t) (core t) (ball t) (e t) n)
    (hcore : ∀ t j i, core t j i ⊆ tube t i) (hx : ∀ t, ∀ j ≤ n, ∀ i, x t ∈ core t j i)
    (he : Tendsto e L (𝓝 0)) (hF₀ : F₀ ≠ ∞) (hF₀' : F₀' ≠ ∞)
    (hm : Tendsto m L (𝓝 F₀)) (hM : Tendsto M L (𝓝 F₀)) (hbase : ∀ t, m t ≤ F t (x t))
    (hlow : ∀ t i, ∀ u ∈ tube t i, m t ≤ F t u) (hhigh : ∀ t u, F t u ≤ M t)
    (hm' : Tendsto m' L (𝓝 F₀')) (hM' : Tendsto M' L (𝓝 F₀')) (hbase' : ∀ t, m' t ≤ F' t (x t))
    (hlow' : ∀ t i, ∀ u ∈ tube t i, m' t ≤ F' t u) (hhigh' : ∀ t u, F' t u ≤ M' t) {S : Finset V}
    (hS : S.card ≤ n) :
    Tendsto (fun t => ∑ A ∈ S.powerset, shuffle μ (k t) s A (F t) (x t) *
      shuffle μ (k t) s (S \ A) (F' t) (x t)) L (𝓝 (sided s S * (F₀ * F₀'))) := by
  have h1 : ∀ A ∈ S.powerset, Tendsto (fun t => shuffle μ (k t) s A (F t) (x t) *
      shuffle μ (k t) s (S \ A) (F' t) (x t)) L
        (𝓝 (orders s A * F₀ * (orders s (S \ A) * F₀'))) := fun A hA => by
    have h2 := shuffle_tendsto (s := s) h hcore hx he hF₀ hm hM hbase hlow hhigh (A := A)
      ((Finset.card_le_card (Finset.mem_powerset.mp hA)).trans hS)
    have h3 := shuffle_tendsto (s := s) h hcore hx he hF₀' hm' hM' hbase' hlow' hhigh' (A := S \ A)
      ((Finset.card_le_card Finset.sdiff_subset).trans hS)
    exact ENNReal.Tendsto.mul h2 (.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF₀')) h3
      (.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF₀))
  have h2 := tendsto_finsetSum S.powerset h1
  have h3 : ∑ A ∈ S.powerset, ((orders s A : ℕ) : ℝ≥0∞) * F₀ * ((orders s (S \ A) : ℕ) * F₀') =
      sided s S * (F₀ * F₀') := by
    rw [← sum_orders]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun A _ => by ring
  rwa [h3] at h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass
end
