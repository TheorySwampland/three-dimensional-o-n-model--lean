module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Choose

/-! Counting samples with replacement as in large-charge/encounter.md (9).
Record the witness and its ordered slots. Filling those slots with a
fresh k-tuple gives an injection that avoids division by the sample size. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Sampling

open Function

variable {α β : Type*} {h k : ℕ} {A : Finset α} {S : Finset (Fin h → α)} {B : Finset β}

/-- The witness may depend on the whole sample. Its ordered values may
be stored in any injective encoding, in particular as a pair. -/
theorem slot_bound (encode : (Fin k → α) → β) (he : Injective encode)
    (hs : ∀ w ∈ S, ∀ i, w i ∈ A)
    (hw : ∀ w ∈ S, ∃ p : Fin k → Fin h, Injective p ∧ encode (w ∘ p) ∈ B) :
    S.card * A.card ^ k ≤ h ^ k * (B.card * A.card ^ h) := by
  classical
  choose p hp hb using (fun w : S => hw w.val w.property)
  let values (w : S) (j : Fin h) : A := ⟨w.val j, hs w.val w.property j⟩
  let save (z : S × (Fin k → A)) : (Fin k → Fin h) × B × (Fin h → A) :=
    (p z.1, ⟨encode (z.1.val ∘ p z.1), hb z.1⟩, extend (p z.1) z.2 (values z.1))
  have hi : Injective save := by
    rintro ⟨w, u⟩ ⟨w', u'⟩ hsave
    have h₁ : p w = p w' := congrArg Prod.fst hsave
    have h₂ : encode (w.val ∘ p w) = encode (w'.val ∘ p w') :=
      congrArg (fun z => z.2.1.val) hsave
    have h₃ : extend (p w) u (values w) = extend (p w') u' (values w') :=
      congrArg (fun z => z.2.2) hsave
    rw [← h₁] at h₂ h₃
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) (funext fun i => ?_)
    · by_cases h : ∃ i, p w i = j
      · obtain ⟨i, rfl⟩ := h
        exact congrFun (he h₂) i
      · have ht := congrFun h₃ j
        rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h] at ht
        exact congrArg Subtype.val ht
    · have ht := congrFun h₃ (p w i)
      rw [(hp w).extend_apply, (hp w).extend_apply] at ht
      exact ht
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective save hi

/-- If the event occupies at least half of all samples, its witnesses
are correspondingly numerous. -/
theorem half_bound (encode : (Fin k → α) → β) (he : Injective encode)
    (ha : 0 < A.card) (hh : A.card ^ h ≤ 2 * S.card)
    (hs : ∀ w ∈ S, ∀ i, w i ∈ A)
    (hw : ∀ w ∈ S, ∃ p : Fin k → Fin h, Injective p ∧ encode (w ∘ p) ∈ B) :
    A.card ^ k ≤ 2 * h ^ k * B.card := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := h) ha)
  calc
    _ = A.card ^ h * A.card ^ k := Nat.mul_comm _ _
    _ ≤ 2 * S.card * A.card ^ k := Nat.mul_le_mul_right _ hh
    _ = 2 * (S.card * A.card ^ k) := Nat.mul_assoc _ _ _
    _ ≤ 2 * (h ^ k * (B.card * A.card ^ h)) :=
      Nat.mul_le_mul_left _ (slot_bound encode he hs hw)
    _ = _ := by simp only [Nat.mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Sampling
