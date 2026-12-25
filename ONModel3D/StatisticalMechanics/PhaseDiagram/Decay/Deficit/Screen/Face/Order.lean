module

public import ONModel3D.Definition
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-! The order of the readings of a set of sites: face by face, on every face phase by
phase, discovery/tilt/thin.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face

/-- The key of a reading: the face, the phase, and the place on the face. -/
def key {S : Finset Site} {m : ℕ} (a : ↥S × Fin m) : ℤ ×ₗ Fin m ×ₗ ℤ ×ₗ ℤ :=
  toLex (a.1.val 0, toLex (a.2, toLex (a.1.val 1, a.1.val 2)))

theorem key_injective {S : Finset Site} {m : ℕ} :
    Function.Injective (key (S := S) (m := m)) := by
  rintro ⟨x, t⟩ ⟨y, t'⟩ h
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨h0, ht, h1, h2⟩ := h
  refine Prod.ext (Subtype.ext (funext fun k => ?_)) ht
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- The readings can be numbered face by face, and phase by phase on every face. -/
theorem exists_step (S : Finset Site) (m : ℕ) : ∃ (K : ℕ) (step : ↥S × Fin m ≃ Fin K),
    (∀ x y t t', x.val 0 < y.val 0 → step (x, t) < step (y, t')) ∧
      ∀ x y t t', x.val 0 = y.val 0 → t < t' → step (x, t) < step (y, t') := by
  let A : Finset (ℤ ×ₗ Fin m ×ₗ ℤ ×ₗ ℤ) := Finset.univ.image (key (S := S))
  let f : ↥S × Fin m → ↥A := fun a => ⟨key a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => key_injective (congrArg Subtype.val h), fun b => ?_⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp b.property
    exact ⟨a, Subtype.ext ha⟩
  let e := (A.orderIsoOfFin rfl).symm
  have he (a b : ↥S × Fin m) (h : key a < key b) : e (f a) < e (f b) := e.lt_iff_lt.mpr h
  refine ⟨_, (Equiv.ofBijective f hf).trans e.toEquiv, fun x y t t' h => he _ _ ?_,
    fun x y t t' h ht => he _ _ ?_⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨h, Prod.Lex.toLex_lt_toLex.mpr (.inl ht)⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face
end
