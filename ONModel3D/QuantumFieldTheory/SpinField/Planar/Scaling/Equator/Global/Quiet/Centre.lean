module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! Quiet centers are specified entirely by real observations. They
do not require a potential on nonstationary limiting orbits. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- Cluster fields reached on late windows with a single limiting level. -/
def centres (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (T L : ℕ → ℝ) : Set X :=
  {P | ∃ (k : ℕ → ℕ) (t : ℕ → ℝ) (q : ℝ),
    Tendsto k atTop atTop ∧ Tendsto t atTop atTop ∧
    (∀ᶠ i in atTop, T (k i) + 2 * L (k i) ≤ t i) ∧
    Window.Flat (M ∘ k) (L ∘ k) t q ∧ Tendsto (Y ∘ t) atTop (𝓝 P)}

variable {Y : ℝ → X} {K F : Set X} {m : X → ℝ}
  {M : ℕ → ℝ → ℝ} {T L : ℕ → ℝ} {q : ℝ} {P : X}

theorem centres_subset (hc : Trajectory Y K) : centres Y M T L ⊆ K := by
  rintro P ⟨_, t, _, _, ht, _, _, hP⟩
  exact (hc.mem P).mpr ⟨t, ht, hP⟩

/-- After the levels settle, each original realization has a further
realization on quiet windows, retaining the same field and level. -/
theorem Level.realize (h : Level M q) {s : ℕ → ℝ}
    (ht : Tendsto s atTop atTop) (hP : Tendsto (Y ∘ s) atTop (𝓝 P))
    (T L : ℕ → ℝ) :
    ∃ (k j : ℕ → ℕ), Tendsto k atTop atTop ∧ Tendsto j atTop atTop ∧
      (∀ᶠ i in atTop, T (k i) + 2 * L (k i) ≤ s (j i)) ∧
      Window.Flat (M ∘ k) (L ∘ k) (s ∘ j) q ∧
      Tendsto (Y ∘ s ∘ j) atTop (𝓝 P) := by
  obtain ⟨ε, _, hε, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hsel (i : ℕ) : ∃ k ≥ i, ∃ j ≥ i, T k + 2 * L k ≤ s j ∧
      ∀ u : ℝ, |u - s j| ≤ L k → |M k u - q| < ε i := by
    obtain ⟨k, hki, hk⟩ := ((eventually_ge_atTop i).and (h _ (hε i))).exists
    obtain ⟨A, hA⟩ := eventually_atTop.mp hk
    obtain ⟨j, hji, hj, hstart⟩ :=
      ((eventually_ge_atTop i).and ((ht.eventually_ge_atTop (A + L k)).and
        (ht.eventually_ge_atTop (T k + 2 * L k)))).exists
    refine ⟨k, hki, j, hji, hstart, fun u hu => hA u ?_⟩
    linarith only [(abs_le.mp hu).1, hj]
  choose k hk j hj hlate hflat using hsel
  have hb : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  refine ⟨k, j, tendsto_atTop_mono hk tendsto_id, hb, Eventually.of_forall hlate, ?_,
    hP.comp hb⟩
  intro r hr
  filter_upwards [hz.eventually_lt_const hr] with i hi u hu
  exact (hflat i u hu).trans hi

theorem Level.cover (h : Level M q) (hc : Trajectory Y K) (T L : ℕ → ℝ) :
    K ⊆ centres Y M T L := by
  intro P hP
  obtain ⟨s, ht, hs⟩ := (hc.mem P).mp hP
  obtain ⟨k, j, hk, hj, hl, hw, hp⟩ := h.realize ht hs T L
  exact ⟨k, s ∘ j, q, hk, ht.comp hj, hl, hw, hp⟩

theorem Level.identify (h : Level M q) (hc : Trajectory Y K)
    (hw : Quiet Y M T L F m) : ∀ P ∈ K, P ∈ F ∧ m P = q := by
  intro P hP
  obtain ⟨s, ht, hs⟩ := (hc.mem P).mp hP
  obtain ⟨k, j, hk, hj, hl, hf, hp⟩ := h.realize ht hs T L
  exact hw k (s ∘ j) P q hk (ht.comp hj) hl hf hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
