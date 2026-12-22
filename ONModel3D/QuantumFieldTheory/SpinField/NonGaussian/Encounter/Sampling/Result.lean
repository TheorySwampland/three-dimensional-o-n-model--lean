module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Sampling.Avoid
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Sampling.Slot

/-! The sample dichotomy in large-charge/encounter.md (9), applied to
the marked sites of large-charge/jointgate.md. The two alternatives use
the same sample space, with no independence assumption about the visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open Function Sampling
open scoped Classical

private theorem fin_two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private theorem pair_injective : Injective (fun t : Fin 2 → Site => (t 0, t 1)) := by
  intro s t he
  funext i
  rcases fin_two i with rfl | rfl
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

private theorem injective_pair {ι : Type} {i j : ι} (h : i ≠ j) :
    Injective (Fin.cons i (fun _ : Fin 1 => j) : Fin 2 → ι) := by
  intro a b he
  rcases fin_two a with rfl | rfl <;>
    rcases fin_two b with rfl | rfl
  · rfl
  · exact (h he).elim
  · exact (h.symm he).elim
  · rfl

/-- Either there are many near pairs, or many separated m-tuples
away from all four external legs, ordered on both marked trails. -/
theorem sampling {A : Finset Site} {first second : Site → ℕ} {m l : ℕ}
    (endpt : Fin 4 → Site) (h₁ : Set.InjOn first ↑A) (h₂ : Set.InjOn second ↑A)
    (hm : 3 ≤ m) (hl : 1 ≤ l) :
    A.card^2 ≤ 2 * (m^2 + 4)^2 * nearCount A l ∨
    A.card^m ≤ 2 * (m^2 + 4)^m * tupleCount A first second endpt m l := by
  by_cases ha : A.card = 0
  · exact .inl (by simp [ha])
  have hp := Nat.pos_of_ne_zero ha
  let h := m^2 + 4
  let S := Fintype.piFinset fun _ : Fin h => A
  let sep (w : Fin h → Site) := Pairwise fun i j => (l : ℝ) ≤ dist (w i) (w j)
  have hs : S.card = A.card ^ h := by simp [S]
  have htotal := S.card_filter_add_card_filter_not sep
  rw [hs] at htotal
  by_cases many : A.card ^ h ≤ 2 * (S.filter sep).card
  · right
    unfold tupleCount
    refine half_bound id injective_id hp many ?_ ?_
    · exact fun _ hw => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1
    · intro w hw
      obtain ⟨hw, hsep⟩ := Finset.mem_filter.mp hw
      have hw' := Fintype.mem_piFinset.mp hw
      obtain ⟨p, hi, hg⟩ := choose_slots endpt h₁ h₂ (show 0 < m by omega) hl
        (by rw [Fintype.card_fin]) hw' hsep
      exact ⟨p, hi, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hw' (p i), hg⟩⟩
  · left
    have hbad : A.card ^ h ≤ 2 * (S.filter fun w => ¬sep w).card := by omega
    unfold nearCount
    refine half_bound (fun t : Fin 2 → Site => (t 0, t 1)) pair_injective hp hbad ?_ ?_
    · exact fun _ hw => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1
    · intro w hw
      obtain ⟨hw, hn⟩ := Finset.mem_filter.mp hw
      have hw' := Fintype.mem_piFinset.mp hw
      have hclose : ∃ i j, i ≠ j ∧ dist (w i) (w j) < (l : ℝ) := by
        by_contra! hc
        exact hn (fun i j hij => hc i j hij)
      obtain ⟨i, j, hij, hd⟩ := hclose
      exact ⟨_, injective_pair hij, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hw' i, hw' j⟩, hd⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end
