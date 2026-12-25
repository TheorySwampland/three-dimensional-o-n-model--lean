module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic

/-! Chains of steps through nested sets around one point, non-gaussianity/plateau/prism.md. A
step into the set of the index `i` has a mass close to one. A chain whose indices do not
increase has a mass close to one, and any other chain has a small mass. A larger index is a
smaller set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass

open MeasureTheory Set
open scoped ENNReal

variable {X ι : Type*} [MeasurableSpace X] [LinearOrder ι] {μ : Measure X} {k : ι → X → X → ℝ≥0∞}
  {e : ℝ≥0∞} {F : X → ℝ≥0∞} {n : ℕ}

/-- One step with the kernel of the index `i`. -/
def step (μ : Measure X) (k : ι → X → X → ℝ≥0∞) (i : ι) (F : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ u, k i x u * F u ∂μ

/-- The chain through the given indices, the first one next to the starting point. -/
def chain (μ : Measure X) (k : ι → X → X → ℝ≥0∞) : List ι → (X → ℝ≥0∞) → X → ℝ≥0∞
  | [], F => F
  | i :: s, F => step μ k i (chain μ k s F)

/-- The properties of the kernels. `core n i` is the part of the set `i` from which `n` more
steps are possible, and `ball i` is a small neighbourhood of the centre. -/
structure Nested (μ : Measure X) (k : ι → X → X → ℝ≥0∞) (tube : ι → Set X) (core : ℕ → ι → Set X)
    (ball : ι → Set X) (e : ℝ≥0∞) (m : ℕ) : Prop where
  measurable : ∀ i x, Measurable (k i x)
  support : ∀ i x u, u ∉ tube i → k i x u = 0
  core_measurable : ∀ n i, MeasurableSet (core n i)
  ball_measurable : ∀ i, MeasurableSet (ball i)
  upper : ∀ i x, ∫⁻ u, k i x u ∂μ ≤ 1 + e
  lower : ∀ n < m, ∀ i, ∀ x ∈ core (n + 1) i, 1 ≤ ∫⁻ u in core n i, k i x u ∂μ + e
  larger : ∀ n ≤ m, ∀ i j, i ≤ j → ∀ u ∈ core n j, u ∈ core n i
  near : ∀ i x, ∫⁻ u in ball i, k i x u ∂μ ≤ e
  far : ∀ i j, i < j → ∀ x ∈ tube i, x ∉ ball i → ∫⁻ u, k j x u ∂μ ≤ e

variable {tube : ι → Set X} {core : ℕ → ι → Set X} {ball : ι → Set X}

theorem step_le (h : Nested μ k tube core ball e n) (i : ι) {M : ℝ≥0∞} (hF : ∀ u ∈ tube i, F u ≤ M)
    (x : X) : step μ k i F x ≤ (1 + e) * M := by
  calc step μ k i F x ≤ ∫⁻ u, k i x u * M ∂μ := lintegral_mono fun u => by
        by_cases hu : u ∈ tube i
        · exact mul_le_mul_right (hF u hu) _
        · simp [h.support i x u hu]
    _ ≤ _ := by
        rw [lintegral_mul_const _ (h.measurable i x)]
        exact mul_le_mul_left (h.upper i x) _

theorem chain_le (h : Nested μ k tube core ball e n) {M : ℝ≥0∞} (hF : ∀ u, F u ≤ M) (s : List ι)
    (x : X) : chain μ k s F x ≤ (1 + e) ^ s.length * M := by
  induction s generalizing x with
  | nil => simpa [chain] using hF x
  | cons i s ih =>
    refine (step_le h i (fun u _ => ih u) x).trans_eq ?_
    rw [List.length_cons, pow_succ]
    ring

/-- A chain whose indices do not increase keeps its mass. -/
theorem chain_ge (h : Nested μ k tube core ball e n) {m : ℝ≥0∞} (hF : ∀ i, ∀ u ∈ tube i, m ≤ F u)
    (hcore : ∀ n i, core n i ⊆ tube i) (s : List ι) (i : ι)
    (hs : (i :: s).IsChain (· ≥ ·)) (hn : s.length ≤ n) (x : X) (hx : x ∈ core s.length i) :
    m ≤ chain μ k s F x + s.length * e * (1 + e) ^ s.length * m := by
  induction s generalizing i x with
  | nil => simpa [chain] using hF i x (hcore _ _ hx)
  | cons j s ih =>
    obtain ⟨hij, hs⟩ := List.isChain_cons_cons.mp hs
    have hn : s.length + 1 ≤ n := hn
    have hx' : x ∈ core (s.length + 1) j := h.larger _ hn j i hij x hx
    set E : ℝ≥0∞ := s.length * e * (1 + e) ^ s.length with hE
    set I := ∫⁻ u in core s.length j, k j x u ∂μ with hI
    have h1 : ∀ u ∈ core s.length j, m ≤ chain μ k s F u + E * m := fun u hu =>
      ih j hs (by omega) u hu
    have h2 : 1 ≤ I + e := h.lower s.length hn j x hx'
    have hk := h.measurable j x
    have h3 : I * m ≤ step μ k j (chain μ k s F) x + (1 + e) * (E * m) := by
      calc I * m = ∫⁻ u in core s.length j, k j x u * m ∂μ := (lintegral_mul_const _ hk).symm
        _ ≤ ∫⁻ u in core s.length j, (k j x u * chain μ k s F u + k j x u * (E * m)) ∂μ := by
            refine setLIntegral_mono' (h.core_measurable _ _) fun u hu => ?_
            rw [← mul_add]
            exact mul_le_mul_right (h1 u hu) _
        _ = (∫⁻ u in core s.length j, k j x u * chain μ k s F u ∂μ) + I * (E * m) := by
            rw [lintegral_add_right _ (hk.mul_const _), lintegral_mul_const _ hk]
        _ ≤ _ := add_le_add (setLIntegral_le_lintegral _ _)
            (mul_le_mul_left ((setLIntegral_le_lintegral _ _).trans (h.upper j x)) _)
    have h4 : e ≤ e * (1 + e) ^ (s.length + 1) := le_mul_of_one_le_right zero_le
      (one_le_pow₀ le_self_add)
    calc m = 1 * m := (one_mul m).symm
      _ ≤ (I + e) * m := mul_le_mul_left h2 _
      _ = I * m + e * m := add_mul _ _ _
      _ ≤ step μ k j (chain μ k s F) x + (1 + e) * (E * m) + e * (1 + e) ^ (s.length + 1) * m :=
          add_le_add h3 (mul_le_mul_left h4 _)
      _ = _ := by
          rw [List.length_cons, chain, hE]
          push_cast
          ring

/-- A chain which enters a smaller set after a larger one has a small mass. -/
theorem chain_small (h : Nested μ k tube core ball e n) {M : ℝ≥0∞} (hF : ∀ u, F u ≤ M) (s : List ι)
    (hs : ¬ s.IsChain (· ≥ ·)) (x : X) : chain μ k s F x ≤ 2 * e * ((1 + e) ^ s.length * M) := by
  induction s generalizing x with
  | nil => exact absurd .nil hs
  | cons i s ih =>
    match s, hs, ih with
    | [], hs, _ => exact absurd (.singleton i) hs
    | j :: s, hs, ih =>
      by_cases hij : j ≤ i
      · have h1 : ¬ (j :: s).IsChain (· ≥ ·) := fun h' => hs (List.isChain_cons_cons.mpr ⟨hij, h'⟩)
        refine (step_le h i (fun u _ => ih h1 u) x).trans_eq ?_
        simp only [List.length_cons]
        ring
      · have hlt := not_le.mp hij
        set B := (1 + e) ^ s.length * M with hB
        have hc (u : X) : chain μ k s F u ≤ B := chain_le h hF s u
        have h1 (u : X) (hu : u ∈ tube i) : chain μ k (j :: s) F u ≤
            (ball i).indicator (fun _ => (1 + e) * B) u + e * B := by
          by_cases hb : u ∈ ball i
          · rw [indicator_of_mem hb]
            exact le_add_right (step_le h j (fun v _ => hc v) u)
          · rw [indicator_of_notMem hb, zero_add]
            calc chain μ k (j :: s) F u ≤ ∫⁻ v, k j u v * B ∂μ :=
                  lintegral_mono fun v => mul_le_mul_right (hc v) _
              _ = (∫⁻ v, k j u v ∂μ) * B := lintegral_mul_const _ (h.measurable j u)
              _ ≤ _ := mul_le_mul_left (h.far i j hlt u hu hb) _
        have hk := h.measurable i x
        have hbm := h.ball_measurable i
        calc chain μ k (i :: j :: s) F x ≤ ∫⁻ u, ((ball i).indicator (fun u => k i x u * ((1 + e) * B)) u +
              k i x u * (e * B)) ∂μ := by
              refine lintegral_mono fun u => ?_
              by_cases hu : u ∈ tube i
              · refine (mul_le_mul_right (h1 u hu) _).trans (le_of_eq ?_)
                rw [mul_add]
                by_cases hb : u ∈ ball i
                · rw [indicator_of_mem hb, indicator_of_mem hb]
                · rw [indicator_of_notMem hb, indicator_of_notMem hb, mul_zero]
              · simp [h.support i x u hu]
          _ = (∫⁻ u in ball i, k i x u ∂μ) * ((1 + e) * B) + (∫⁻ u, k i x u ∂μ) * (e * B) := by
              rw [lintegral_add_right _ (hk.mul_const _), lintegral_indicator hbm,
                lintegral_mul_const _ hk, lintegral_mul_const _ hk]
          _ ≤ e * ((1 + e) * B) + (1 + e) * (e * B) :=
              add_le_add (mul_le_mul_left (h.near i x) _) (mul_le_mul_left (h.upper i x) _)
          _ = 2 * e * ((1 + e) ^ (s.length + 1) * M) := by rw [hB, pow_succ]; ring
          _ ≤ _ := by
              refine mul_le_mul_right (mul_le_mul_left ?_ _) _
              exact pow_le_pow_right₀ le_self_add (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass
end
