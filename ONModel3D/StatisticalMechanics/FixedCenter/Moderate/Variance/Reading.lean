module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Visit
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Shift
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Chance
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Cost
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement

/-! The readings which enter the cost of one visit are bounded and measurable, and the
pendant which is visited next has not been read, research/critical-state/work/moderate.md,
section 四. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

open MeasureTheory LeeYang PhaseDiagram

section Unread

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] {a b : Fin N} (hab : a ≠ b)
  {H : (Vertex T → Spin N) → ℝ} (e : Fin (Fintype.card T) ≃ T) (l : ℝ) (ω : T → Bool)

theorem mem_visited {σ : Vertex T → Spin N} {n : ℕ} {v : Vertex T}
    (h : v ∈ visited hab H e l ω σ n) :
    ∃ m, ∃ hm : m < Fintype.card T, m < n ∧ v = .inr (e ⟨m, hm⟩) := by
  induction n with
  | zero => simp [visited] at h
  | succ n ih =>
    have hr (h : v ∈ visited hab H e l ω σ n) : ∃ m, ∃ hm : m < Fintype.card T, m < n + 1 ∧
        v = .inr (e ⟨m, hm⟩) :=
      let ⟨m, hm, hn, hv⟩ := ih h
      ⟨m, hm, hn.trans n.lt_succ_self, hv⟩
    simp only [visited] at h
    split_ifs at h with hn hl
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨n, hn, n.lt_succ_self, rfl⟩
      · exact hr h
    · exact hr h
    · exact hr h

/-- The pendant which is visited next has not been read. -/
theorem visited_unread (σ : Vertex T → Spin N) (n : Fin (Fintype.card T)) :
    .inr (e n) ∉ visited hab H e l ω σ n := by
  intro h
  obtain ⟨m, hm, hn, hv⟩ := mem_visited hab e l ω h
  exact hn.ne' (congrArg Fin.val (e.injective (Sum.inr_injective hv)))

end Unread

variable {N : ℕ+} {a b c : Fin N} (hab : a ≠ b)

theorem abs_coordinate_le {I : Type} (v : I) (j : Fin N) (σ : I → Spin N) :
    |coordinate v j σ| ≤ 1 :=
  (PiLp.norm_apply_le (σ v).val j).trans_eq (norm_eq_of_mem_sphere (σ v))

theorem continuous_coordinate {I : Type} (v : I) (j : Fin N) :
    Continuous (coordinate (N := N) v j) :=
  (EuclideanSpace.proj j).continuous.comp (continuous_subtypeVal.comp (continuous_apply v))

theorem continuous_dyadic (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ) :
    Continuous (dyadicAction β a b k s h) := Compare.continuous_pendant β _ a b s h

variable {I : Type} [Fintype I] [DecidableEq I] {H F : (I → Spin N) → ℝ}

theorem tame_look (hH : Continuous H) (hF : Continuous F) {R : (I → Spin N) → Finset I}
    (hR : Record.Levels R) : Tame fun σ => look hab H F (R σ) σ := by
  obtain ⟨M, hM⟩ := Record.exists_bound hF
  exact ⟨Record.measurable_adapted_look hab hH hF hR, M,
    fun σ => Record.abs_look_le hab hH hF hM σ⟩

theorem look_empty (hH : Continuous H) (hF : Continuous F) (σ : I → Spin N) :
    look hab H F ∅ σ = mean H F := by
  have h : look hab H F ∅ = fun _ => look hab H F ∅ σ :=
    funext fun τ => Record.known_look hab σ τ fun i hi => absurd hi (Finset.notMem_empty i)
  rw [← Record.mean_look (S := ∅) hab hH hF, h, LayerBridge.Capacity.mean_const hH]

/-- Measurability of the cost. -/
theorem measurable_cost {X : Type*} [MeasurableSpace X] (h p l : ℝ) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => cost h p l (f x) (g x) := by
  unfold cost
  exact Measurable.ite (measurableSet_le measurable_const hf)
    (((measurable_const.div (measurable_const.mul (hf.pow_const 2))).add
      ((hg.pow_const 2).div (measurable_const.mul hf))).add measurable_const)
    (hf.div_const h)

theorem cost_nonneg {h p l x d : ℝ} (hh : 0 < h) (hp : 0 < p) (hx : 0 ≤ x) :
    0 ≤ cost h p l x d := by
  unfold cost
  split_ifs <;> positivity

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
