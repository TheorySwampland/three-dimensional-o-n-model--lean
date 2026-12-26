module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup

/-! Splitting and transporting signed configurations as multisets.
Forgetting the signs retains every occurrence of a position. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open QFTInfra.Foundation

variable {n m : ℕ}

theorem tags_append (p : Fin n → Sign) (q : Fin m → Sign) (x : Config 2 n) (y : Config 2 m) :
    tags (Fin.append p q) (Fin.append x y) = tags p x + tags q y := by
  unfold tags
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem move_add (f : Point 2 → Point 2) (a b : Marks) : move f (a+b) = move f a + move f b := by
  simp only [move,Prod.fst_add,Prod.snd_add,Multiset.map_add]
  rfl

theorem tags_move (f : Point 2 → Point 2) (p : Fin n → Sign) (x : Config 2 n) :
    tags p (f ∘ x) = move f (tags p x) := by
  let L : Marks →+ Marks := ⟨⟨move f, by simp [move]⟩, move_add f⟩
  change tags p (f ∘ x) = L (tags p x)
  rw [tags,tags,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change mark (p i) (f (x i)) = move f (mark (p i) (x i))
  cases p i <;> simp [mark,move]

theorem tags_flip (p : Fin n → Sign) (x : Config 2 n) :
    tags (Sign.flip ∘ p) x = (tags p x).swap := by
  let L : Marks →+ Marks := ⟨⟨Prod.swap, Prod.swap_zero⟩, Prod.swap_add⟩
  change tags (Sign.flip ∘ p) x = L (tags p x)
  rw [tags,tags,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases p i <;> rfl

theorem support_tags (p : Fin n → Sign) (x : Config 2 n) :
    support (tags p x) = ↑(List.ofFn x) := by
  rw [support,tags,Prod.fst_sum,Prod.snd_sum,← Finset.sum_add_distrib]
  have h := Multiset.sum_map_singleton (↑(List.ofFn x) : Multiset (Point 2))
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  cases p i <;> simp [mark]

theorem support_emit (w : Word) (h : Config 2 w.m) :
    support (emit w h) = ↑(List.ofFn (Fin.append (Fin.append w.x w.y) (w.y+h))) := by
  rw [emit, ← tags_append, ← tags_append, support_tags]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
