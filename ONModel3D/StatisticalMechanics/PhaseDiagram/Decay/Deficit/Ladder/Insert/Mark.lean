module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.General

/-! A label on the first slot of the inserted tables: it sits on the first new slot or on
the first old slot. See positive/insert.md, the section on symmetrization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V ι : Type} [Fintype V] [DecidableEq V] {b n : ℕ} [NeZero b] (Λ : Scale V)

/-- The first slot. -/
def head (z : Full V b n) : V := z.2 (Pick.origin b z.1.val)

open scoped Classical in
/-- The inserted tables with the first slot in a set. -/
def markFull (I : Set V) (M : Full V b n → ι → ℝ) (z : Full V b n) (i : ι) : ℝ :=
  if head z ∈ I then M z i else 0

open scoped Classical in
/-- The split tables with the first new slot in a set. -/
def markNew (I : Set V) (M : Split V b n → ι → ℝ) (q : Split V b n) (i : ι) : ℝ :=
  if q.2.1 0 ∈ I then M q i else 0

/-- The first of the old slots lies in a set. -/
def Starts {k : ℕ} (I : Set V) (y : Fin k → V) : Prop := ∃ h : 0 < k, y ⟨0,h⟩ ∈ I

open scoped Classical in
/-- The split tables with the first old slot in a set. -/
def markOld (I : Set V) (M : Split V b n → ι → ℝ) (q : Split V b n) (i : ι) : ℝ :=
  if Starts I q.2.2 then M q i else 0

omit [Fintype V] [DecidableEq V] in
/-- A label of the inserted tables is on a new or on an old slot. -/
theorem mark_insertion (I : Set V) (M : Split V b n → ι → ℝ) :
    markFull I (insertion Λ (fun _ _ => True) M) = fun z i =>
      insertion Λ (fun k S => Pick.origin b k ∈ S.1) (markNew I M) z i +
        insertion Λ (fun k S => Pick.origin b k ∉ S.1) (markOld I M) z i := by
  classical
  funext ⟨k,z⟩ i
  simp only [markFull, insertion, ← sum_add_distrib, ite_true]
  have h1 (S : Pick b k.val) :
      (if Pick.origin b k.val ∈ S.1 then Λ.coef z S * markNew I M ⟨k,S.split z⟩ i else 0) +
        (if Pick.origin b k.val ∉ S.1 then Λ.coef z S * markOld I M ⟨k,S.split z⟩ i else 0) =
      if head (⟨k,z⟩ : Full V b n) ∈ I then Λ.coef z S * M ⟨k,S.split z⟩ i else 0 := by
    by_cases h : Pick.origin b k.val ∈ S.1
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero, markNew]
      have h2 : (S.split z).1 0 = head (⟨k,z⟩ : Full V b n) :=
        congrArg z (S.equiv_zero_of_mem h)
      rw [h2]
      split_ifs <;> simp
    · have hk : 0 < k.val := by
        by_contra! hk
        have h3 : #S.1 = Fintype.card (Fin (b+k.val)) := by
          rw [S.2, Fintype.card_fin]; omega
        exact h (by rw [(card_eq_iff_eq_univ _).mp h3]; exact mem_univ _)
      rw [ite_eq_right h, ite_eq_left h, zero_add, markOld]
      have h2 : Starts I (S.split z).2 ↔ head (⟨k,z⟩ : Full V b n) ∈ I := by
        have h3 : (S.split z).2 ⟨0,hk⟩ = head (⟨k,z⟩ : Full V b n) :=
          congrArg z (S.equiv_zero_of_notMem h hk)
        rw [← h3]
        exact ⟨fun ⟨_,h4⟩ => h4, fun h4 => ⟨hk,h4⟩⟩
      simp only [h2]
      split_ifs <;> simp
  simp only [h1]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
theorem Even.markNew {M : Split V b n → ι → ℝ} (h : Even M) (I : Set V) : Even (markNew I M) :=
  fun k x y c i => by simp only [Insert.markNew, h k x y c i]

theorem swap_target_zero {k : ℕ} (c : Fin k) (h : 0 < k) :
    Equiv.swap (target c) c ⟨0,h⟩ = ⟨0,h⟩ := by
  unfold target
  split_ifs with h1
  · refine Equiv.swap_apply_of_ne_of_ne (fun h2 => ?_) fun h2 => h1.2 ?_
    · exact absurd (Fin.mk.inj h2) (by norm_num)
    · rw [← h2]
  · rw [Equiv.swap_self]; rfl

omit [Fintype V] [DecidableEq V] [NeZero b] in
theorem Even.markOld {M : Split V b n → ι → ℝ} (h : Even M) (I : Set V) : Even (markOld I M) :=
  fun k x y c i => by
    have h1 : Starts I (fun j => y (Equiv.swap (target c) c j)) ↔ Starts I y := by
      constructor
      · rintro ⟨h2,h3⟩
        exact ⟨h2, (congrArg (fun j => y j ∈ I) (swap_target_zero c h2)).mp h3⟩
      · rintro ⟨h2,h3⟩
        exact ⟨h2, (congrArg (fun j => y j ∈ I) (swap_target_zero c h2)).mpr h3⟩
    by_cases h2 : Starts I y
    · exact (ite_eq_left (h1.mpr h2)).trans ((h k x y c i).trans (ite_eq_left h2).symm)
    · exact (ite_eq_right fun h3 => h2 (h1.mp h3)).trans (ite_eq_right h2).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
