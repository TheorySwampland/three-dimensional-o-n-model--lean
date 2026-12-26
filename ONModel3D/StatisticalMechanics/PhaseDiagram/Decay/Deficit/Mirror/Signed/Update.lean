module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Fault

/-! A simultaneous update at the labels free for every displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed

open Finset

open MeasureTheory Cumulant

variable {ι Ω 𝒰 : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable [DecidableEq ι] {S : Batch ι Ω 𝒰 μ} {A : ℝ} {j e e' : ℕ} {s : State ι}
  {D : Dress ι Ω Unit} {C : Finset (Option ι)} {f g i : ι}

def Batch.Free (S : Batch ι Ω 𝒰 μ) (j : ℕ) (s : State ι) (i : ι) : Prop :=
  ∃ C ∈ s.blocks, some i ∈ C ∧ ∀ u, (S.frame u).free j C i

variable [Fintype ι]

theorem Batch.Valid.renew (V : S.Valid A j 2 0 s D) (h : S.Good)
    (hj : 1 ≤ j) (hj' : j ≤ S.base.last) (hC : C ∈ s.blocks) (hi : some i ∈ C) :
    S.Valid A j 2 0 (s.renew j i) (S.base.renewDress j D i) :=
  fun u => (V u).renew (h u) hj hj' hC hi

variable [Fintype 𝒰] [IsProbabilityMeasure μ]

theorem Batch.Valid.renew_le (V : S.Valid A j 2 0 s D) (h : S.Good)
    (hj : 1 ≤ j) (hj' : j ≤ S.base.last) (hC : C ∈ s.blocks) (hi : some i ∈ C)
    (hf : ∀ u, (S.frame u).free j C i) :
    |S.total s D - S.total s (S.base.renewDress j D i)| ≤
      S.base.error S.weight A j (S.base.weight s) := by
  refine Batch.error fun u => ?_
  have he := (V u).renew_value (h u) hj hj' hC hi (hf u) (fun _ => 1)
  simp only [Fintype.sum_unique, abs_one, one_mul] at he
  exact he

theorem Batch.Valid.many (V : S.Valid A j 2 0 s D) (h : S.Good) (ha : 0 ≤ A)
    (hj : 1 ≤ j) (hj' : j ≤ S.base.last) (T : Finset ι) (hf : ∀ i ∈ T, S.Free j s i) :
    ∃ D' : Dress ι Ω Unit, S.Valid A j 2 0
      ⟨s.blocks, fun i => if i ∈ T then j else s.time i, s.edge⟩ D' ∧
      |S.total s D - S.total s D'| ≤ #T * S.base.error S.weight A j (S.base.weight s) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨D, by simpa using V, by simp⟩
  | insert i T hi ih =>
    obtain ⟨D', V', he⟩ := ih fun k hk => hf k (mem_insert_of_mem hk)
    obtain ⟨C,hC,hiC,hf'⟩ := hf i (mem_insert_self _ _)
    have hv := V'.renew h hj hj' (C := C) hC hiC
    have ht := V'.renew_le h hj hj' (C := C) hC hiC hf'
    refine ⟨S.base.renewDress j D' i, ?_, ?_⟩
    · convert hv using 1
      refine State.ext rfl (funext fun k => ?_) rfl
      by_cases hk : k = i
      · subst k
        simp [State.renew]
      · simp [State.renew, hk]
    · have hw : S.base.weight ⟨s.blocks, fun i => if i ∈ T then j else s.time i, s.edge⟩ ≤
          S.base.weight s := Tower.weight_time_le (h S.origin) fun k => by
        split
        · exact ((V S.origin).entry k).time
        · exact le_rfl
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (abs_sub_le _ (S.total s D') _).trans (add_le_add he
        (ht.trans (Tower.error_mono (h S.origin) S.weight ha hw)))

theorem Batch.Valid.update (V : S.Valid A j 2 2 s D) (h : S.Good) (ha : 0 ≤ A)
    (hj : 1 ≤ j) (hj' : j ≤ S.base.last)
    (hf : ∀ i, State.Free S.base.frame j s i → S.Free j s i) :
    ∃ D' : Dress ι Ω Unit, S.Valid A j 0 0 (s.update S.base.frame j) D' ∧
      |S.total s D - S.total (s.update S.base.frame j) D'| ≤
        S.base.label * S.base.error S.weight A j (S.base.weight s) := by
  classical
  let T := univ.filter (State.Free S.base.frame j s)
  obtain ⟨D',V',he⟩ := (V.weaken le_rfl (Nat.zero_le 2)).many h ha hj hj' T fun i hi =>
    hf i (mem_filter.1 hi).2
  refine ⟨D', ?_, he.trans (mul_le_mul_of_nonneg_right ?_
    (Tower.error_nonneg (h S.origin) _ ha (Tower.weight_pos (h S.origin) s).le))⟩
  · convert V'.weaken (Nat.zero_le _) le_rfl using 1
    refine State.ext rfl (funext fun i => ?_) rfl
    simp [State.update, T]
  · have ht : T.map .some ⊆ s.blocks.biUnion id := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hk
      obtain ⟨C, hC, hiC, _⟩ := (mem_filter.1 hi).2
      exact mem_biUnion.2 ⟨C, hC, hiC⟩
    have hb := (card_le_card ht).trans (card_biUnion_le.trans V.card)
    rw [card_map] at hb
    exact_mod_cast hb

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
