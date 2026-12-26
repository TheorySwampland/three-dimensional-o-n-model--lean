module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Prefix

/-! Measurability of the tests and the histories before and after each coin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (ω : Tape T R)
  (i : Slot T R)

def pre (σ : Vertex T → Spin N) := read hab H P ω σ i
def post (σ : Vertex T → Spin N) := collected hab H P ω σ (Set.Iic i)

open Classical in
theorem post_eq (σ : Vertex T → Spin N) :
    post hab H P ω i σ = if picked hab H P ω σ i then
      insert (.inr (P.site i)) (pre hab H P ω i σ) else pre hab H P ω i σ := by
  ext v
  have he : v ∈ post hab H P ω i σ ↔
      v = .inr (P.site i) ∧ picked hab H P ω σ i ∨ v ∈ pre hab H P ω i σ := by
    rw [post, pre, mem_collected, mem_read]
    constructor
    · rintro ⟨j,hj,ha⟩
      rcases (Set.mem_Iic.mp hj).lt_or_eq with h | rfl
      · exact Or.inr ⟨j,h,ha⟩
      · exact Or.inl ha
    · rintro (h | ⟨j,hj,ha⟩)
      · exact ⟨i,Set.mem_Iic.mpr le_rfl,h⟩
      · exact ⟨j,hj.le,ha⟩
  rw [he]
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h]

theorem pre_subset_post (σ : Vertex T → Spin N) :
    pre hab H P ω i σ ⊆ post hab H P ω i σ := by
  rw [post_eq]
  split
  · exact Finset.subset_insert _ _
  · exact subset_rfl

theorem adapted_pre : Adapted a b (pre hab H P ω i) := adapted_read hab H P ω i
theorem adapted_post : Adapted a b (post hab H P ω i) :=
  adapted_collected hab H P ω (IsLowerSet.Iic i)

theorem measurableSet_enter_of_before
    (hm : ∀ j < i, MeasurableSet {σ | accept hab H P ω σ j}) :
    MeasurableSet {σ | enter hab H P ω σ i} := by
  have he : {σ | enter hab H P ω σ i} =
      ⋂ j, ⋂ (_ : j < i), ⋂ (_ : P.site j = P.site i), {σ | ¬accept hab H P ω σ j} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, enter]
  rw [he]
  exact .iInter fun j => .iInter fun hj => .iInter fun _ => (hm j hj).compl

omit [DecidableEq T] in
theorem continuous_statistic (a b : Fin N) : Continuous (statistic P a b i) := by
  unfold statistic
  by_cases h : P.byTwo (stage i) = true
  · simp only [h, ite_true]
    fun_prop
  · simp only [ite_eq_right h]
    fun_prop

variable (hH : Continuous H)
include hH

theorem measurableSet_accept : MeasurableSet {σ | accept hab H P ω σ i} := by
  induction i using (wellFounded_lt (α := Slot T R)).induction with
  | h i ih =>
    have hr : Record.Levels fun σ => read hab H P ω σ i := by
      simp_rw [read_eq]
      exact levels_collected hab H P ω ih
    simp_rw [accept_iff]
    exact (measurableSet_enter_of_before hab H P ω i ih).inter
      (measurableSet_le measurable_const
        (Record.measurable_adapted_look hab hH (continuous_statistic P i a b) hr))

theorem measurableSet_enter : MeasurableSet {σ | enter hab H P ω σ i} :=
  measurableSet_enter_of_before hab H P ω i fun j _ => measurableSet_accept hab H P ω j hH

theorem levels_pre : Record.Levels (pre hab H P ω i) := by
  unfold pre
  simp_rw [read_eq]
  exact levels_collected hab H P ω fun j _ => measurableSet_accept hab H P ω j hH

theorem levels_post : Record.Levels (post hab H P ω i) :=
  levels_collected hab H P ω fun j _ => measurableSet_accept hab H P ω j hH

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
