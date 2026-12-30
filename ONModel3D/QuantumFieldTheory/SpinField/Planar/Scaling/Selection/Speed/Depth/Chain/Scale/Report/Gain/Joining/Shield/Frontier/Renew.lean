module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Rank

/-! Renew one hit or the whole list. The same induction
also justifies the posterior report by starting each child list
alone. There is no loss proportional to the terminal depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {L : Layout T}
    {I O S : Finset T} {e : T} {b : ℕ} {μ ν : Measure Ω}
    {J g : T → Ω → ℝ} {f : Ω → ℝ} {q C ε B : ℝ}
    {X : Survey T Ω} {V : ℕ}

theorem Step.covered (h : Step X L μ ν ε q B e) (he : e ∉ I)
    (hg₂ : Good X L μ ν ε e (X.second e))
    (hi : Covered X L μ ν ε q I)
    (hs : ∀ S ∈ X.choices e, Disjoint S I → Covered X L μ ν ε q (S ∪ I)) :
    Covered X L μ ν ε q (insert e I) := by
  intro b O hb hio g hg
  obtain ⟨ho,hd⟩ := disjoint_insert_left.mp hio
  rw [insert_union] at hb
  have he' : e ∉ I ∪ O := by simp [he,ho]
  let p := I.card + 2*O.card
  have hf : ∀ {f}, Good X L μ ν ε e f →
      mixed μ X.hit (Function.update g e f) I (insert e O) ≤ q^2*q^p := by
    intro f hf
    have hp := hi (O := insert e O) (b := b) (by rwa [union_insert])
      (disjoint_insert_right.mpr ⟨he,hd⟩) _ (good_insert hg hf)
    rw [card_insert_of_notMem ho] at hp
    rw [← pow_add,show 2+p = I.card+2*(O.card+1) by unfold p; omega]
    exact hp
  have hm : ∀ S ∈ X.choices e, mixed μ X.hit g (S ∪ I) O ≤ q^S.card*q^p := by
    intro S hS
    obtain ⟨hsi,hb'⟩ := hb.replace he' (h.children S hS)
    obtain ⟨hi',ho'⟩ := disjoint_union_right.mp hsi
    have hp := hs S hS hi' (b := b) (O := O) (by rwa [union_assoc])
      (disjoint_union_left.mpr ⟨ho',hd⟩) g hg
    rw [card_union_of_disjoint hi',Nat.add_assoc] at hp
    rwa [← pow_add]
  calc
    _ ≤ B * (q^2*q^p + q^2*q^p + ∑ S ∈ X.choices e, q^S.card*q^p) :=
      (h.renew he' hd (hb.rest he').2 g hg).trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (hf h.first) (hf hg₂)) (sum_le_sum hm)) h.budget.nonneg)
    _ = (B*(q^2+q^2+total (X.choices e) q))*q^p := by
      rw [mul_assoc B,add_mul,add_mul,total,sum_mul]
    _ ≤ q*q^p := mul_le_mul_of_nonneg_right h.budget.pay (pow_nonneg h.budget.gain.le _)
    _ = _ := by
      rw [card_insert_of_notMem he,show I.card+1+2*O.card = p+1 by unfold p; omega,
        pow_succ']

variable [Fintype T] [IsFiniteMeasure ν]

theorem covered (h₀ : Reserve L μ ν q C V) (hd : Deep X L μ ν ε q)
    (hj : ∀ i, Bounded (X.hit i)) (ha : Sparse X L μ ν ε q)
    (hs : ∀ e, L.level e ≤ L.last → Step X L μ ν ε q B e)
    (I : Finset T) : Covered X L μ ν ε q I := by
  generalize hm : rank L I = m
  induction m using Nat.strong_induction_on generalizing I with
  | ind m ih =>
    by_cases hi : I = ∅
    · subst I
      intro hb _ g hg
      rw [empty_union] at hb
      simpa [mixed_done] using ha hb g hg
    obtain ⟨e,he⟩ := ne_empty_iff_nonempty.mp hi
    by_cases ht : L.last < L.level e
    · exact fun hb hio _ hg => h₀.done hd hj hb hio he ht hg
    have hu := not_lt.mp ht
    have h := hs e hu
    let J := I.erase e
    have he' : e ∉ J := notMem_erase _ _
    rw [← show insert e J = I from insert_erase he] at hm ⊢
    subst m
    refine h.covered he' (h.second hd ?_) (ih _ (rank_remove he') _ rfl) ?_
    · intro S hS
      exact ih _ ((h.children _ hS).fresh hu he') _ rfl
    intro S hS hsi
    exact ih _ ((h.children _ hS).continue_lt hu he' hsi) _ rfl

theorem sparse_hits (h₀ : Reserve L μ ν q C V) (hd : Deep X L μ ν ε q)
    (hj : ∀ i, Bounded (X.hit i)) (ha : Sparse X L μ ν ε q)
    (hs : ∀ e, L.level e ≤ L.last → Step X L μ ν ε q B e)
    (hb : Batch L b I) : moment μ X.hit I ≤ q^I.card :=
  Covered.raw (covered h₀ hd hj ha hs I) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
