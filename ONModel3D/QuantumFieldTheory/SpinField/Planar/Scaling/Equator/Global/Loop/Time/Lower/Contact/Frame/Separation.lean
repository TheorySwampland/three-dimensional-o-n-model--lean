module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Character

/-! Four circle labels separate each tuple outside the completed support. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

variable {A B C D : Type*} {R : A → B → C → D → Prop}

/-- The product character is identically one on the support and separates the chosen outside tuple. -/
theorem separate (hu : UniqueCompletion R) (hr : Rectangular R)
    {a : A} {b : B} {c : C} {d : D} (h : ¬ R a b c d) :
    ∃ (z₁ : A → Circle) (z₂ : B → Circle) (z₃ : C → Circle) (z₄ : D → Circle),
      (∀ a' b' c' d', R a' b' c' d' → z₁ a' * z₂ b' * z₃ c' * z₄ d' = 1) ∧
      1 ≤ ‖((z₁ a * z₂ b * z₃ c * z₄ d : Circle) : ℂ) - 1‖ := by
  let E := coordinatesAt hu hr a b c
  let : CommGroup D := E.group
  have hg : E.first a * E.second b * E.third c * E.fourth d ≠ 1 :=
    fun hg => h ((E.relates a b c d).mpr hg)
  obtain ⟨φ,hφ⟩ := character_far hg
  refine ⟨φ ∘ E.first, φ ∘ E.second, φ ∘ E.third, φ ∘ E.fourth, ?_, ?_⟩
  · intro a' b' c' d' hs
    simp only [Function.comp_apply, ← map_mul, (E.relates a' b' c' d').mp hs, map_one]
  · simpa only [Function.comp_apply, ← map_mul] using hφ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
