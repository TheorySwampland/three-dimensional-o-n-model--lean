module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Letter

/-!
# Labels and positions of a word

Colors are counted letter by letter, and every spin word is written with
labels and positions, so that continuity in the positions applies to it.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound (Base)

variable {w : Word}

theorem color_spinAt (j i : Fin 2) (p : Point 2) :
    color j (spinAt i p) = if i = j then 1 else 0 := by
  unfold color spinAt
  rw [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero]
  simp

theorem card_color (hw : Magnetic w) : Multiset.card w = color 0 w + color 1 w := by
  induction w using Multiset.induction_on with
  | empty => rfl
  | cons a w ih =>
    have hi := ih fun b hb => hw b (Multiset.mem_cons_of_mem hb)
    obtain ⟨i, hi'⟩ := hw a (Multiset.mem_cons_self a w)
    have hc (j : Fin 2) : color j (a ::ₘ w) = color j w + if i = j then 1 else 0 := by
      unfold color
      rw [Multiset.countP_cons, hi']
      simp
    rw [Multiset.card_cons, hi, hc, hc]
    fin_cases i <;> simp <;> omega

theorem word_cons {n : ℕ} (b : Base) (l : Fin n → Base) (p : Point 2) (y : Config 2 n) :
    word (Fin.cons b l) (Fin.cons p y) = {(b, p)} + word l y := by
  unfold word
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ]
  rfl

theorem word_separated {n : ℕ} (l : Fin n → Base) (y : Config 2 n) :
    Separated (word l y) ↔ Function.Injective y := by
  unfold Separated word
  rw [Multiset.map_map, Fin.univ_val_map, Multiset.coe_nodup]
  exact List.nodup_ofFn

theorem word_magnetic {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) :
    Magnetic (word (.inl ∘ l) y) := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
  exact ⟨l i, rfl⟩

theorem word_color {n : ℕ} (l : Fin n → Base) (x y : Config 2 n) (j : Fin 2) :
    color j (word l x) = color j (word l y) := by
  unfold color word
  rw [Multiset.countP_map, Multiset.countP_map]

/-- Every spin word has labels and positions. -/
theorem exists_word (hw : Magnetic w) : ∃ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n),
    w = word (.inl ∘ l) y := by
  induction w using Multiset.induction_on with
  | empty => exact ⟨0, Fin.elim0, Fin.elim0, rfl⟩
  | cons a w ih =>
    obtain ⟨n, l, y, he⟩ := ih fun b hb => hw b (Multiset.mem_cons_of_mem hb)
    obtain ⟨i, hi⟩ := hw a (Multiset.mem_cons_self a w)
    refine ⟨n + 1, Fin.cons i l, Fin.cons a.2 y, ?_⟩
    have hl : (.inl ∘ (Fin.cons i l : Fin (n + 1) → Fin 2) : Fin (n + 1) → Base) =
        Fin.cons (.inl i) (.inl ∘ l) := by
      funext k
      refine Fin.cases rfl (fun k => rfl) k
    rw [hl, word_cons, ← he, ← hi]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
