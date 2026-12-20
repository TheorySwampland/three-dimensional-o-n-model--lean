module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RevealCoin
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-! Adaptive sampling of disjoint edge sets, continuity/scalar-variance/finite.md,
lines 77–88. The induction keeps the full observed history, without conditioning
on the final number of sets reached. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal

variable {E ι : Type*} [DecidableEq E]

/-- Decisions may use only the edges outside the unexamined blocks. -/
def Adapted (T : ι → Finset E) (pick : Finset ι → (E → Bool) → Option ι) : Prop :=
  ∀ D ω τ, (∀ e, e ∉ D.biUnion T → ω e = τ e) → pick D ω = pick D τ

/-- At least this many queries were made and each of them failed. -/
def failed [DecidableEq ι] (T : ι → Finset E) (pick : Finset ι → (E → Bool) → Option ι) :
    ℕ → Finset ι → Set (E → Bool)
  | 0, _ => Set.univ
  | j+1, D => {ω | ∃ c ∈ D, pick D ω = some c ∧ ω ∉ opened (T c) ∧
      ω ∈ failed T pick j (D.erase c)}

variable [Fintype E]

theorem prob_biUnion (p : ℝ) (D : Finset ι) (H : ι → Set (E → Bool))
    (hd : (D : Set ι).PairwiseDisjoint H) :
    prob p (⋃ i ∈ D, H i) = ∑ i ∈ D, prob p (H i) := by
  simp only [prob, Finset.indicator_biUnion_apply D H hd]
  exact Finset.sum_comm

variable [DecidableEq ι] {T : ι → Finset E} {pick : Finset ι → (E → Bool) → Option ι}
  {C : Finset ι} {p : ℝ} {b : ℕ}

theorem history_le (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : (C : Set ι).PairwiseDisjoint T)
    (hb : ∀ c ∈ C, (T c).card ≤ b) (ha : Adapted T pick) (j : ℕ)
    {D : Finset ι} (hs : D ⊆ C) (A : Set (E → Bool))
    (hA : ∀ ω τ, (∀ e, e ∉ D.biUnion T → ω e = τ e) → (ω ∈ A ↔ τ ∈ A)) :
    prob p (A ∩ failed T pick j D) ≤ prob p A * (1-p^b)^j := by
  have hq : 0 ≤ 1 - p^b := sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2)
  induction j generalizing D A with
  | zero => simp [failed]
  | succ j ih =>
    let H (c : ι) := {ω | ω ∈ A ∧ pick D ω = some c}
    let B (c : ι) := H c \ opened (T c)
    let G (c : ι) := B c ∩ failed T pick j (D.erase c)
    have hdis : (D : Set ι).PairwiseDisjoint H := by
      intro c _ d _ hcd
      exact Set.disjoint_left.mpr fun _ hc hd' => hcd (Option.some.inj (hc.2.symm.trans hd'.2))
    have hg : (D : Set ι).PairwiseDisjoint G := fun _ hc _ hd' hcd =>
      (hdis hc hd' hcd).mono (fun _ h => h.1.1) (fun _ h => h.1.1)
    have he : A ∩ failed T pick (j+1) D = ⋃ c ∈ D, G c := by
      ext ω
      simp only [failed, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
        G, B, H, Set.mem_sdiff, exists_prop]
      constructor
      · rintro ⟨hω, c, hc, hpick, hno, htail⟩
        exact ⟨c, hc, ⟨⟨hω, hpick⟩, hno⟩, htail⟩
      · rintro ⟨c, hc, ⟨⟨hω, hpick⟩, hno⟩, htail⟩
        exact ⟨hω, c, hc, hpick, hno, htail⟩
    have hH (c : ι) (ω τ : E → Bool) (h : ∀ e, e ∉ D.biUnion T → ω e = τ e) :
        ω ∈ H c ↔ τ ∈ H c :=
      and_congr (hA _ _ h) (by rw [ha _ _ _ h])
    have hstep (c : ι) (hc : c ∈ D) : prob p (G c) ≤ prob p (H c) * (1-p^b)^(j+1) := by
      have hind : prob p (B c) = prob p (H c) * (1 - p^(T c).card) :=
        prob_not_opened p (H c) (T c) fun ω τ h =>
          hH c ω τ (fun e he' => h e fun hmem => he' (Finset.mem_biUnion.mpr ⟨c,hc,hmem⟩))
      have hB (ω τ : E → Bool) (h : ∀ e, e ∉ (D.erase c).biUnion T → ω e = τ e) :
          ω ∈ B c ↔ τ ∈ B c := by
        have he' (e) (hmem : e ∈ T c) : ω e = τ e := by
          apply h
          intro hin
          obtain ⟨d, hdc, hed⟩ := Finset.mem_biUnion.mp hin
          exact Finset.disjoint_left.mp (hd (hs (Finset.mem_of_mem_erase hdc)) (hs hc)
            (Finset.ne_of_mem_erase hdc)) hed hmem
        refine and_congr (hH c ω τ fun e hnot => h e fun he'' =>
          hnot (Finset.biUnion_subset_biUnion_of_subset_left T (Finset.erase_subset c D) he''))
          (not_congr ?_)
        exact forall_congr' fun e => forall_congr' fun hmem => by rw [he' e hmem]
      refine (ih ((Finset.erase_subset c D).trans hs) (B c) hB).trans ?_
      rw [hind, pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (pow_le_pow_of_le_one hp.1 hp.2 (hb c (hs hc))) _)
        (prob_nonneg hp _)) (pow_nonneg hq _)
    rw [he, prob_biUnion p D G hg]
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.sum_mul, ← prob_biUnion p D H hdis]
    refine mul_le_mul_of_nonneg_right (prob_mono hp ?_) (pow_nonneg hq _)
    exact Set.iUnion₂_subset fun _ _ _ h => h.1

theorem failed_le (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : (C : Set ι).PairwiseDisjoint T)
    (hb : ∀ c ∈ C, (T c).card ≤ b) (ha : Adapted T pick) (j : ℕ) :
    prob p (failed T pick j C) ≤ (1-p^b)^j := by
  simpa only [Set.univ_inter, prob_univ, one_mul] using
    history_le hp hd hb ha j (Finset.Subset.refl C) Set.univ (fun _ _ _ => Iff.rfl)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Reveal
end
