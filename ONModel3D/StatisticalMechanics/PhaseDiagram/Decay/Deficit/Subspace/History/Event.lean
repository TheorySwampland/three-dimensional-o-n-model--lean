module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Segment.Maximal

/-! A single exceptional event for a finite family of posterior estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Report Screen

variable {V Ω : Type} [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
    {μ : Measure Ω} {A B : Record K → Prop} {u v : ℝ}

/-- A bound simultaneous on a set of records, up to a given exceptional mass. -/
def Outside (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    (u : ℝ) (A : Record K → Prop) : Prop :=
  ∃ bad : Record K → ℝ, (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧
    P.mean q μ bad ≤ u ∧ ∀ ξ, bad ξ = 0 → A ξ

namespace Outside

theorem mono (h : Outside P q μ u A) (hu : u ≤ v) (ha : ∀ ξ, A ξ → B ξ) :
    Outside P q μ v B := by
  obtain ⟨f, hf, h₁, h₂⟩ := h
  exact ⟨f, hf, h₁.trans hu, fun ξ hξ => ha ξ (h₂ ξ hξ)⟩

theorem imp (h : Outside P q μ u A) (ha : ∀ ξ, A ξ → B ξ) :
    Outside P q μ u B := h.mono le_rfl ha

theorem of_forall (h : ∀ ξ, A ξ) : Outside P q μ 0 A := by
  refine ⟨fun _ => 0, fun _ => .inl rfl, ?_, fun ξ _ => h ξ⟩
  simp [Protocol.mean_law]

theorem both (ha : Outside P q μ u A) (hb : Outside P q μ v B) (hq : Regular q μ) :
    Outside P q μ (u + v) (fun ξ => A ξ ∧ B ξ) := by
  obtain ⟨f, hf, f₁, f₂⟩ := ha
  obtain ⟨g, hg, g₁, g₂⟩ := hb
  refine ⟨fun ξ => max (f ξ) (g ξ), ?_, le_trans ?_ (add_le_add f₁ g₁), ?_⟩
  · intro ξ
    rcases hf ξ with h | h <;> rcases hg ξ with h' | h' <;> simp [h, h']
  · rw [P.mean_law, P.mean_law, P.mean_law, ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (prior_nonneg hq _)
    rcases hf ξ with h | h <;> rcases hg ξ with h' | h' <;> norm_num [h, h']
  · intro ξ h
    refine ⟨f₂ ξ ?_, g₂ ξ ?_⟩
    · rcases hf ξ with h' | h'
      · exact h'
      · linarith [le_max_left (f ξ) (g ξ)]
    · rcases hg ξ with h' | h'
      · exact h'
      · linarith [le_max_right (f ξ) (g ξ)]

theorem all {I : Type} {s : Finset I} {F : I → Record K → Prop} {cost : I → ℝ}
    (hq : Regular q μ) (h : ∀ i ∈ s, Outside P q μ (cost i) (F i)) :
    Outside P q μ (∑ i ∈ s, cost i) (fun ξ => ∀ i ∈ s, F i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (of_forall (P := P) (q := q) (μ := μ) (A := fun _ => True)
      (fun _ => trivial))
  | insert i s hi ih =>
    rw [sum_insert hi]
    refine ((h i (mem_insert_self _ _)).both
      (ih fun j hj => h j (mem_insert_of_mem hj)) hq).imp ?_
    intro ξ hξ j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hξ.1
    · exact hξ.2 j hj

theorem uniform {I : Type} {s : Finset I} {F : I → Record K → Prop}
    (hq : Regular q μ) (h : ∀ i ∈ s, Outside P q μ u (F i)) :
    Outside P q μ (#s * u) (fun ξ => ∀ i ∈ s, F i ξ) := by
  simpa only [sum_const, nsmul_eq_mul] using all (cost := fun _ => u) hq h

variable [IsProbabilityMeasure μ]

/-- Uniform in time, including the right endpoint and the empty segment. -/
theorem maximal (P : Protocol V K) (hq : Regular q μ) {G : Ω → ℝ}
    (hG : ∀ σ, 0 ≤ G σ) (hi : Integrable G μ) (hv : 0 < v)
    (hu : ∫ σ, G σ ∂μ ≤ v * u) :
    Outside P q μ u (fun ξ => ∀ l ≤ K, P.cond q μ l (fun _ => G) ξ ≤ v) := by
  classical
  refine ⟨fun ξ => if ∃ l ≤ K, v ≤ P.cond q μ l (fun _ => G) ξ then 1 else 0,
    fun _ => by beta_reduce; split <;> simp, le_of_mul_le_mul_left
      ((maximal_exp hq hG hi v).trans hu) hv, fun ξ hξ l hl => ?_⟩
  exact le_of_not_gt fun h => one_ne_zero ((ite_eq_left (show ∃ j ≤ K,
    v ≤ P.cond q μ j (fun _ => G) ξ from ⟨l, hl, h.le⟩)).symm.trans hξ)

end Outside

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
