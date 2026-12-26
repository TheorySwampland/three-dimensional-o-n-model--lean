module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Definition

/-! Record the possible origins of a leg and keep the layer information
when both legs lie on one sheet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

variable {I : Type} {p t k : I → ℕ} {x : Node × I}

theorem layers_ne (hx : layers p t k x ≠ 0) : p x.2 ≠ 0 ∨ t x.2 ≠ 0 ∨ k x.2 ≠ 0 := by
  rcases x with ⟨_ | (_ | _), i⟩
  · exact .inl hx
  · exact .inr (.inr hx)
  · exact .inr (.inl hx)

theorem layers_single_ne [DecidableEq I] {i : I} (hx : layers p t (Pi.single i 1) x ≠ 0) :
    p x.2 ≠ 0 ∨ t x.2 ≠ 0 ∨ x.2 = i :=
  (layers_ne hx).imp_right fun ht => ht.imp_right fun hi =>
    by_contra fun h => hi (Pi.single_eq_of_ne h _)

theorem layers_same_ne {n s l : I → ℕ} {y : Node × I}
    (hx : layers p t k x ≠ 0) (hy : layers n s l y ≠ 0) (he : x.1 = y.1) :
    (p x.2 ≠ 0 ∧ n y.2 ≠ 0) ∨ (t x.2 ≠ 0 ∧ s y.2 ≠ 0) ∨ (k x.2 ≠ 0 ∧ l y.2 ≠ 0) := by
  rcases x with ⟨a, x⟩
  rcases y with ⟨b, y⟩
  change a = b at he
  subst b
  rcases a with _ | (_ | _)
  · exact .inl ⟨hx, hy⟩
  · exact .inr (.inr ⟨hx, hy⟩)
  · exact .inr (.inl ⟨hx, hy⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
