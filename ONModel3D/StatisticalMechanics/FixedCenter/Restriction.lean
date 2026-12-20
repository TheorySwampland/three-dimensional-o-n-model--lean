module

public import ONModel3D.StatisticalMechanics.FixedCenter.Test

/-! Restriction and translation of the two lists in center-plane/twoblock.md,
lines 9–15 and 34–36. Only sites change, so repetitions and conjugations
are retained. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

variable {N : ℕ+} {i j : Fin N} {A : Finset (Fin N)} {U V : Type}

def support (p : Letters Site) : Finset Site := (p.map Prod.fst).toFinset

def restrict (p : Letters Site) (Ω : Finset Site) (hp : support p ⊆ Ω) : Letters ↥Ω :=
  p.attach.map fun l =>
    (⟨l.val.1, hp (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l.val, l.property, rfl⟩))⟩, l.val.2)

theorem map_restrict (p : Letters Site) (Ω : Finset Site) (hp : support p ⊆ Ω) :
    (restrict p Ω hp).map (fun l => (l.1.val, l.2)) = p := by
  rw [restrict, List.map_map]
  exact List.attach_map_subtype_val p

def moveLetters (a : Site) (p : Letters Site) : Letters Site :=
  p.map fun l => (a + l.1, l.2)

theorem word_reindex (p : Letters U) (f : U → V) (z : V → ℝ × ℝ) :
    word p (z ∘ f) = word (p.map (fun l => (f l.1, l.2))) z := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    obtain ⟨u, b⟩ := l
    rw [List.map_cons, word, word, ih]
    rfl

theorem word_shift (a : Site) (p : Letters Site) (z : Site → ℝ × ℝ) :
    word p (fun x => z (a + x)) = word (moveLetters a p) z :=
  word_reindex p (a + ·) z

variable (D : Radial.Split A i j)

theorem test_reindex (t : ℝ) (p q : Letters U) (f : U → V) (σ : V → Spin N) :
    test D t p q (σ ∘ f) =
      test D t (p.map (fun l => (f l.1, l.2))) (q.map (fun l => (f l.1, l.2))) σ := by
  rw [test_eq, test_eq, first, second, first, second, ← word_reindex, ← word_reindex]
  rfl

theorem test_fill (t : ℝ) (p q : Letters Site) (Ω : Finset Site)
    (hp : support p ⊆ Ω) (hq : support q ⊆ Ω)
    (σ : SpinConfiguration N) (η : Pattern N Ω) :
    test D t p q (fillRegion Ω σ η) = test D t (restrict p Ω hp) (restrict q Ω hq) η := by
  have he : fillRegion Ω σ η ∘ (fun x : ↥Ω => x.val) = η := by
    funext x
    simp only [Function.comp_apply, fillRegion, dite_eq_left x.property]
  have h := test_reindex D t (restrict p Ω hp) (restrict q Ω hq)
    (fun x : ↥Ω => x.val) (fillRegion Ω σ η)
  rw [he, map_restrict, map_restrict] at h
  exact h.symm

theorem test_shift (t : ℝ) (p q : Letters Site) (a : Site) (σ : SpinConfiguration N) :
    test D t p q (shift a σ) = test D t (moveLetters a p) (moveLetters a q) σ :=
  test_reindex D t p q (a + ·) σ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
