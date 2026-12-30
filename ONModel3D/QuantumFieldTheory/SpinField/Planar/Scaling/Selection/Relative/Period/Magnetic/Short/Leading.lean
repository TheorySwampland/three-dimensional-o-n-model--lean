module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Shells
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Gap

/-! A separated odd magnetic cluster has a two-component leading
coefficient independent of the exterior test. Each coordinate of
the weighted remainder is bounded in the stationary algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Network.Flow
open Critical (Spacing)
open Letter.Period.Magnetic.Germ (WeakBound)

def lens (b : Spacing) (n : ℕ) : Spacing :=
  ⟨(b.val⁻¹)^n,pow_pos (inv_pos.mpr b.property) _⟩

theorem lens_val (b : Spacing) (n : ℕ) : (lens b n).val = (b.val⁻¹)^n := rfl

theorem lens_zero (b : Spacing) : lens b 0 = Frame.unit.2 := by
  apply Subtype.ext
  exact pow_zero _

variable {J : Type} [CommRing J] [Algebra ℝ J]

structure Leading (H : Family → J) (b : Spacing) (γ : ℝ) (h : J) : Prop where
  unit : IsUnit h
  odd : ∀ I : Family, Plain I → Function.Injective (fun i => (I.2 i).center) → Odd I.1 →
    ∃ c : Fin 2 → J, ∀ O : Family, Plain O → Function.Injective (fun i => (O.2 i).center) →
      (∀ i, (O.2 i).center ≠ 0) → WeakBound (fun n : ℕ => γ^n •
        (H (join O (Slot.shrinkBy (lens b n) I)) -
          h^n * ∑ j, c j * H (join O (leaf (Frame.unit,j)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
