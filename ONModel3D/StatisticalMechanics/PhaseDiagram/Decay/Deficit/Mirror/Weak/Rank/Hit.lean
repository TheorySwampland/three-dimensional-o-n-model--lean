module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Earn

/-! The two tangential axes pay one unit of rank per vertex. A repeated partner and an extra direction pay seven sixths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset Module Table.Rank
open Cumulant.Count (along)

variable {ι : Type} [DecidableEq ι] {i j k : ι} {T : ι → ι → Set (ι → Fin 3 → ℝ)}
  {a b : ℝ} {P Q : Finset ι}

variable {c d : Fin 3}

def Hit (T : ι → ι → Set (ι → Fin 3 → ℝ)) (i j : ι) (c : Fin 3) :=
  ∃ w ∈ T i j, w i = direction (along c)

omit [DecidableEq ι] in
theorem Hit.one (h : Hit T i j c) (hj : j ∈ P) : 1 ≤ own T i P :=
  finrank_pos_iff_exists_ne_zero.mpr ⟨⟨direction (along c),Submodule.subset_span ⟨j,hj,h⟩⟩,
    fun he => Cumulant.Count.along_one c (congrArg Subtype.val he)⟩

omit [DecidableEq ι] in
theorem Hit.two (h : Hit T i j c) (h' : Hit T i k d) (hcd : c ≠ d)
    (hj : j ∈ P) (hk : k ∈ P) : 2 ≤ own T i P := by
  have hr := finrank_span_eq_card (Cumulant.Count.along_two hcd)
  rw [Fintype.card_fin] at hr
  refine le_trans hr.ge (Submodule.finrank_mono ?_)
  refine Submodule.span_mono ?_
  rintro _ ⟨i',rfl⟩
  fin_cases i'
  · exact ⟨j,hj,h⟩
  · exact ⟨k,hk,h'⟩

theorem mean_single (T : ι → ι → Set (ι → Fin 3 → ℝ)) (i j : ι) :
    (own T i {j} : ℝ) ≤ 2 * localMean T i {j} := by
  have hh := average_step (fun P => (own T i P : ℝ)) {j}
  rw [card_singleton,sum_singleton,erase_singleton] at hh
  have hh' : 0 ≤ localMean T i ∅ := by simp [localMean,average]
  unfold localMean at hh' ⊢
  push_cast at hh
  linarith

theorem mean_pair (hjk : j ≠ k) :
    (own T i {j} : ℝ) + own T i {k} + 2 * own T i {j,k} ≤ 6 * localMean T i {j,k} := by
  have hh := average_step (fun P => (own T i P : ℝ)) {j,k}
  have hn : j ∉ ({k} : Finset ι) := by simpa
  rw [card_insert_of_notMem hn,card_singleton,sum_insert hn,sum_singleton,
    erase_insert hn,erase_insert_of_ne hjk,erase_singleton] at hh
  push_cast at hh
  change (_ : ℝ) * localMean T i {j,k} = _ + (localMean T i {k} + localMean T i {j}) at hh
  linarith [mean_single T i j,mean_single T i k]

variable [Fintype ι]

theorem Hit.base (h : Hit T i j c) (h' : Hit T i k d) (hcd : c ≠ d)
    (hj : j ≠ i) (hk : k ≠ i) : Earn T i 1 := by
  by_cases he : j = k
  · subst k
    refine earn (Q := {j}) (by simp [Ne.symm hj]) ?_
    have h₂ : (2:ℝ) ≤ own T i {j} := by exact_mod_cast h.two h' hcd (mem_singleton_self _) (mem_singleton_self _)
    linarith [mean_single T i j]
  refine earn (Q := {j,k}) (by simp [Ne.symm hj,Ne.symm hk]) ?_
  have h₂ : (2:ℝ) ≤ own T i {j,k} := by
    exact_mod_cast h.two h' hcd (mem_insert_self j {k}) (mem_insert_of_mem (mem_singleton_self k))
  have ha : (1:ℝ) ≤ own T i {j} := by exact_mod_cast h.one (mem_singleton_self _)
  have hb : (1:ℝ) ≤ own T i {k} := by exact_mod_cast h'.one (mem_singleton_self _)
  linarith [mean_pair (T := T) (i := i) he]

theorem Hit.more (h : Hit T i j c) (h' : Hit T i j d) (hcd : c ≠ d)
    {e : Fin 3} (he : Hit T i k e) (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) :
    Earn T i (7/6) := by
  refine earn (Q := {j,k}) (by simp [Ne.symm hj,Ne.symm hk]) ?_
  have ha : (2:ℝ) ≤ own T i {j} := by exact_mod_cast h.two h' hcd (mem_singleton_self _) (mem_singleton_self _)
  have hb : (1:ℝ) ≤ own T i {k} := by exact_mod_cast he.one (mem_singleton_self _)
  have hc : (own T i {j} : ℝ) ≤ own T i {j,k} := Nat.cast_le.mpr (own_mono (T := T) (i := i) (show ({j} : Finset ι) ⊆ {j,k} by simp))
  linarith [mean_pair (T := T) (i := i) hjk]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
