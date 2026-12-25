module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Adapt
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement

/-! The sets `visited` of a sweep are read sets in the sense of `Reads`, and their level
sets are measurable for a continuous action. See research/critical-state/work/moderate.md,
section 三, item 1, and section 四. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] {a b : Fin N} (hab : a ≠ b)
  {H : (Vertex T → Spin N) → ℝ} (e : Fin (Fintype.card T) ≃ T) (l : ℝ) (ω : T → Bool)

/-- One step of the sweep for a fixed set of read pendants. -/
def step (H : (Vertex T → Spin N) → ℝ) (n : ℕ) (σ : Vertex T → Spin N)
    (R : Finset (Vertex T)) : Finset (Vertex T) :=
  if hn : n < Fintype.card T then
    if l ≤ look hab H (fun η => (η (.inr (e ⟨n, hn⟩))).val a) R σ ∧ ω (e ⟨n, hn⟩) = true then
      insert (.inr (e ⟨n, hn⟩)) R
    else R
  else R

theorem visited_succ (n : ℕ) (σ : Vertex T → Spin N) :
    visited hab H e l ω σ (n + 1) = step hab e l ω H n σ (visited hab H e l ω σ n) := rfl

theorem subset_step (n : ℕ) (σ : Vertex T → Spin N) (R : Finset (Vertex T)) :
    R ⊆ step hab e l ω H n σ R := by
  rw [step]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact subset_rfl
  · exact subset_rfl

theorem step_known (n : ℕ) (R : Finset (Vertex T)) (σ τ : Vertex T → Spin N)
    (h : ∀ i ∈ R, spinProj a b (σ i) = spinProj a b (τ i)) :
    step hab e l ω H n τ R = step hab e l ω H n σ R := by
  simp only [step, known_look hab σ τ h]

theorem adapted_visited (n : ℕ) : Adapted a b fun σ => visited hab H e l ω σ n := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro σ τ h
    simp only [visited_succ] at h ⊢
    have h' : ∀ i ∈ visited hab H e l ω σ n, spinProj a b (σ i) = spinProj a b (τ i) :=
      fun i hi => h i (subset_step hab e l ω n σ _ hi)
    rw [show visited hab H e l ω τ n = visited hab H e l ω σ n from ih σ τ h']
    exact step_known hab e l ω n _ σ τ h'

theorem visited_subset (n : ℕ) (σ : Vertex T → Spin N) :
    visited hab H e l ω σ n ⊆ chosen ω := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    rw [visited_succ, step]
    split_ifs with hn hc
    · refine Finset.insert_subset ?_ ih
      exact Finset.mem_map.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩, rfl⟩
    · exact ih
    · exact ih

theorem measurable_step (hH : Continuous H) (n : ℕ) (R S : Finset (Vertex T)) :
    MeasurableSet {σ | step hab e l ω H n σ R = S} := by
  by_cases hn : n < Fintype.card T
  · have hc : Continuous fun η : Vertex T → Spin N => (η (.inr (e ⟨n, hn⟩))).val a := by fun_prop
    have hs := (continuous_look (S := R) hab hH hc).measurable (measurableSet_Ici (a := l))
    simp only [step, dite_eq_left hn]
    by_cases hw : ω (e ⟨n, hn⟩) = true
    · simp only [hw, and_true]
      have h1 : MeasurableSet {σ : Vertex T → Spin N |
          l ≤ look hab H (fun η => (η (.inr (e ⟨n, hn⟩))).val a) R σ} := hs
      exact measurableSet_eq_fun (Measurable.ite h1 measurable_const measurable_const)
        measurable_const
    · simp [hw]
  · simp only [step, dite_eq_right hn, MeasurableSet.const]

/-- The level sets of the read sets of a sweep are measurable. -/
theorem levels_visited (hH : Continuous H) (n : ℕ) :
    Levels fun σ => visited hab H e l ω σ n := by
  induction n with
  | zero => exact fun S => MeasurableSet.const (∅ = S)
  | succ n ih =>
    intro S
    have h : {σ | visited hab H e l ω σ (n + 1) = S} =
        ⋃ R, {σ | visited hab H e l ω σ n = R} ∩ {σ | step hab e l ω H n σ R = S} := by
      ext σ
      simp [visited_succ]
    rw [h]
    exact .iUnion fun R => (ih R).inter (measurable_step hab e l ω hH n R S)

/-- The sets of a sweep are known from what they have read. -/
theorem reads_visited (hH : Continuous H) (n : ℕ) :
    Moderate.Reads a b fun ω σ => visited hab H e l ω σ n :=
  fun ω => ⟨adapted_visited hab e l ω n, levels_visited hab e l ω hH n, visited_subset hab e l ω n⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
