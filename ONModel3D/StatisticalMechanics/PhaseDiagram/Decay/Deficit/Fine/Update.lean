module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Error

/-! Update the same set of free labels in all terms of a mixed difference.
The new weights are specified so that a difference can be joined at this layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice

open MeasureTheory Finset Cumulant

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [DecidableEq ι] [Fintype ι] {W : Choice ι Ω μ} {H : Finset ι} {l : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {i : ι} {A : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Ready.renew (V : W.Ready H A l 2 0 s D) (hg : ∀ U, (W.view U).Good)
    (hl : 1 ≤ l) (hl' : l ≤ W.base.last) (hC : C ∈ s.blocks) (hi : some i ∈ C) :
    W.Ready H A l 2 0 (s.renew l i) (W.base.renewDress l D i) :=
  ⟨fun U hU => (V.valid U hU).renew (hg U) hl hl' hC hi, V.single⟩

/-- A label separated in its block for all choices of the pending displacements. -/
def Free (W : Choice ι Ω μ) (H : Finset ι) (l : ℕ) (s : State ι) (i : ι) : Prop :=
  ∃ C ∈ s.blocks, some i ∈ C ∧ ∀ U ⊆ H, (W.frame U).free l C i

theorem Ready.renew_many_test (V : W.Ready H A l 2 0 s D) (hg : ∀ U, (W.view U).Good)
    {Z : Ω → ℝ} (hZ : W.Probes Z)
    (ha : 0 ≤ A) (hl : 1 ≤ l) (hl' : l ≤ W.base.last) (T : Finset ι)
    (ht : ∀ i ∈ T, W.Free H l s i) :
    ∃ D' : Dress ι Ω Unit, W.Ready H A l 2 0
      ⟨s.blocks, fun i => if i ∈ T then l else s.time i, s.edge⟩ D' ∧
        (∀ i ∈ T, D'.filter i = W.base.kernel l) ∧
        |W.assess Z H s D - W.assess Z H s D'| ≤ #T * W.cost H A l (W.base.weight s) := by
  induction T using Finset.induction_on with
  | empty =>
    have ht : (fun i => if i ∈ (∅ : Finset ι) then l else s.time i) = s.time := by simp
    rw [ht]
    exact ⟨D, V, by simp, by simp⟩
  | insert i T hi ih =>
    obtain ⟨D',V',hf,hb⟩ := ih fun k hk => ht k (mem_insert_of_mem hk)
    obtain ⟨C,hC,hiC,hsep⟩ := ht i (mem_insert_self _ _)
    have hr := V'.renew hg hl hl' (C := C) hC hiC
    have he := V'.renew_test hg hZ hl hl' (C := C) hC hiC hsep
    refine ⟨W.base.renewDress l D' i, ?_, ?_, ?_⟩
    · convert hr using 1
      refine State.ext rfl (funext fun k => ?_) rfl
      by_cases h : k = i
      · subst k; simp [State.renew]
      · simp [State.renew, h]
    · intro k hk
      by_cases h : k = i
      · subst k; simp [Tower.renewDress]
      · simp only [Tower.renewDress, Function.update_of_ne h]
        exact hf k ((mem_insert.mp hk).resolve_left h)
    · have hw : W.base.weight ⟨s.blocks, fun i => if i ∈ T then l else s.time i, s.edge⟩ ≤
          W.base.weight s := Tower.weight_time_le (hg ∅) fun k => by
            split
            · exact ((V.valid ∅ (empty_subset _)).entry k).time
            · exact le_rfl
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (abs_sub_le _ (W.assess Z H s D') _).trans (add_le_add hb (he.trans (cost_mono hg ha hw)))

theorem Ready.renew_many (V : W.Ready H A l 2 0 s D) (hg : ∀ U, (W.view U).Good)
    (ha : 0 ≤ A) (hl : 1 ≤ l) (hl' : l ≤ W.base.last) (T : Finset ι)
    (ht : ∀ i ∈ T, W.Free H l s i) :
    ∃ D' : Dress ι Ω Unit, W.Ready H A l 2 0
      ⟨s.blocks, fun i => if i ∈ T then l else s.time i, s.edge⟩ D' ∧
        (∀ i ∈ T, D'.filter i = W.base.kernel l) ∧
        |W.total H s D - W.total H s D'| ≤ #T * W.cost H A l (W.base.weight s) :=
  V.renew_many_test hg (own hg) ha hl hl' T ht

/-- The update follows the unshifted frame and leaves every newly replaced
average available for joining. -/
theorem Ready.update_test (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    {Z : Ω → ℝ} (hZ : W.Probes Z)
    (ha : 0 ≤ A) (hl : 1 ≤ l) (hl' : l ≤ W.base.last)
    (hf : ∀ i, State.Free W.base.frame l s i → W.Free H l s i) :
    ∃ D' : Dress ι Ω Unit, W.Ready H A l 0 0 (s.update W.base.frame l) D' ∧
      (∀ i, State.Free W.base.frame l s i → D'.filter i = W.base.kernel l) ∧
      |W.assess Z H s D - W.assess Z H s D'| ≤ W.base.label * W.cost H A l (W.base.weight s) := by
  classical
  let T := univ.filter (State.Free W.base.frame l s)
  obtain ⟨D',V',hD,hb⟩ := (V.weaken le_rfl (Nat.zero_le 2)).renew_many_test hg hZ ha hl hl' T
    (fun i hi => hf i (mem_filter.mp hi).2)
  have hT : T.map .some ⊆ s.blocks.biUnion id := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    obtain ⟨C,hC,hiC,-⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨C,hC,hiC⟩
  have hc := (card_le_card hT).trans (card_biUnion_le.trans V.card)
  rw [card_map] at hc
  refine ⟨D', ?_, fun i hi => hD i (mem_filter.mpr ⟨mem_univ _,hi⟩), hb.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (cost_nonneg hg ha (Tower.weight_pos (hg ∅) s).le))⟩
  convert V'.weaken (Nat.zero_le _) le_rfl using 1
  refine State.ext rfl (funext fun k => ?_) rfl
  simp [State.update, T]

theorem Ready.update (V : W.Ready H A l 2 2 s D) (hg : ∀ U, (W.view U).Good)
    (ha : 0 ≤ A) (hl : 1 ≤ l) (hl' : l ≤ W.base.last)
    (hf : ∀ i, State.Free W.base.frame l s i → W.Free H l s i) :
    ∃ D' : Dress ι Ω Unit, W.Ready H A l 0 0 (s.update W.base.frame l) D' ∧
      (∀ i, State.Free W.base.frame l s i → D'.filter i = W.base.kernel l) ∧
      |W.total H s D - W.total H s D'| ≤ W.base.label * W.cost H A l (W.base.weight s) :=
  V.update_test hg (own hg) ha hl hl' hf

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice
end
